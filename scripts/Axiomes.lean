import PeirceLean

/-!
  Contrôle des axiomes. Rien dans ce dépôt ne doit s'appuyer sur autre chose que les trois
  axiomes usuels de Lean ; en particulier, aucune preuve laissée en suspens (`sorryAx`).
  Se lance par `lake env lean scripts/Axiomes.lean`.
-/

open Lean

/-- Parcourt tout ce dont dépend `n` et retient les axiomes rencontrés. -/
partial def parcourir (env : Environment) (n : Name) :
    StateM (Std.HashSet Name × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  let lire (e : Expr) : StateM (Std.HashSet Name × Array Name) Unit :=
    e.getUsedConstants.forM (parcourir env)
  match env.find? n with
  | some (.axiomInfo v) =>
    modify fun s => (s.1, s.2.push n)
    lire v.type
  | some (.defnInfo v) => lire v.type; lire v.value
  | some (.thmInfo v) => lire v.type; lire v.value
  | some (.opaqueInfo v) => lire v.type; lire v.value
  | some (.inductInfo v) => lire v.type; v.ctors.forM (parcourir env)
  | some (.ctorInfo v) => lire v.type
  | some (.recInfo v) => lire v.type
  | _ => pure ()

run_cmd do
  let env ← getEnv
  let permis : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut noms : Array Name := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`PeirceLean).isPrefixOf m then
      noms := noms ++ d.constNames
  if noms.isEmpty then throwError "aucun énoncé trouvé"
  let (_, (vus, axiomes)) := (noms.forM (parcourir env)).run ({}, #[])
  let fautes := axiomes.filter (fun a => !permis.contains a)
  unless fautes.isEmpty do
    throwError "axiomes non permis : {fautes.toList.take 20}"
  -- Le noyau commun à tous les cadres ne doit employer aucun axiome.
  let mut noyau : Array Name := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m == `PeirceLean.Cadres.SansAxiome then
      noyau := noyau ++ d.constNames
  if noyau.isEmpty then throwError "le noyau sans axiome est introuvable"
  let (_, (_, axiomesNoyau)) := (noyau.forM (parcourir env)).run ({}, #[])
  unless axiomesNoyau.isEmpty do
    throwError "le noyau emploie des axiomes : {axiomesNoyau.toList}"
  logInfo m!"noyau commun : {noyau.size} déclarations, aucun axiome."
  logInfo m!"{noms.size} déclarations du dépôt, {vus.size} avec ce dont elles dépendent. {
    ""}Axiomes : {axiomes.toList}."
