#!/usr/bin/env python3
"""Contrôle la forme du dépôt. Sort en erreur au moindre défaut.

Enquêtes : sections présentes, statut valide, théorèmes Lean cités existants, index complet
et d'accord avec les fichiers.
Tous les textes : liens internes valides, liens vers la bibliothèque munis du passage visé,
page imprimée et page du fichier cohérentes d'un lien à l'autre.
Carte et lexique : les noms Lean entre accents graves existent.
Lean : chaque fichier est importé par PeirceLean.lean, donc vérifié."""
import collections, pathlib, re, sys

RACINE = pathlib.Path(__file__).resolve().parent.parent
SECTIONS = ["Question", "Statut", "Textes", "Littérature secondaire", "Raisonnement",
            "Conclusion", "Preuves Lean", "Ce qui ferait réviser", "Historique"]
STATUTS = {"ouverte", "close", "rouverte", "abandonnée"}
CONFIANCES = {"forte", "moyenne", "faible"}
REF = re.compile(r"`(PeirceLean/[\w/]+\.lean)`\s*:\s*`([\w.']+)`")
DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([\w.']+)", re.M)
RAYONS = re.compile(r"\[([^\]]*)\]\(https://rayons\.kenoseme\.fr/lire/([\w-]+)\?page=(\d+)"
                    r"(&passage=[^)]+)?\)( \(page entière\))?")
INTERNE = re.compile(r"\]\((?!https?:|#|mailto:)([^)#\s]+)(?:#[^)]*)?\)")
# Les volumes où l'écart entre page imprimée et page du fichier change en cours de route.
ECARTS_MULTIPLES = {"Peirce1976NewIII": {42, 44}, "Stjernfelt2007Diagrammatology": {8, 20}}

erreurs = []

def section(texte, nom):
    m = re.search(rf"^## {re.escape(nom)}\s*$(.*?)(?=^## |\Z)", texte, re.M | re.S)
    return m.group(1) if m else None

def statut(texte):
    m = re.search(r"Statut\s*:\s*(\S+)\s*—\s*confiance\s*:\s*(\S+)", section(texte, "Statut") or "")
    return (m.group(1), m.group(2)) if m else None

# Les noms déclarés dans chaque fichier Lean.
noms = {}
for f in sorted((RACINE / "PeirceLean").rglob("*.lean")):
    chemin = f.relative_to(RACINE).as_posix()
    noms[chemin] = {n.split(".")[-1] for n in DECLARATION.findall(f.read_text(encoding="utf-8"))}
tous = set().union(*noms.values())
importes = set(re.findall(r"^import (\S+)", (RACINE / "PeirceLean.lean").read_text(encoding="utf-8"), re.M))
for chemin in noms:
    if chemin[:-5].replace("/", ".") not in importes:
        erreurs.append(f"PeirceLean.lean n'importe pas {chemin} : ce fichier n'est pas vérifié")

# Les enquêtes et leur index.
fichiers = sorted((RACINE / "enquetes").glob("E[0-9][0-9][0-9]-*.md"))
index = (RACINE / "enquetes" / "INDEX.md").read_text(encoding="utf-8")
for f in fichiers:
    t = f.read_text(encoding="utf-8")
    for s in SECTIONS:
        if section(t, s) is None:
            erreurs.append(f"{f.name} : section « {s} » absente")
    st = statut(t)
    if not st or st[0] not in STATUTS or st[1] not in CONFIANCES:
        erreurs.append(f"{f.name} : ligne de statut invalide")
    preuves = section(t, "Preuves Lean") or ""
    refs = REF.findall(preuves)
    if not refs and "aucune" not in preuves.lower():
        erreurs.append(f"{f.name} : ni théorème cité ni mention « aucune »")
    for chemin, nom in refs:
        if chemin not in noms:
            erreurs.append(f"{f.name} : fichier {chemin} introuvable")
        elif nom.split(".")[-1] not in noms[chemin]:
            erreurs.append(f"{f.name} : théorème {nom} absent de {chemin}")
    ligne = re.search(rf"^\|[^\n]*\({re.escape(f.name)}\)[^\n]*$", index, re.M)
    if not ligne:
        erreurs.append(f"INDEX.md ne mentionne pas {f.name}")
    elif st:
        cases = [c.strip() for c in ligne.group(0).strip("|").split("|")]
        if tuple(cases[2:4]) != st:
            erreurs.append(f"INDEX.md donne {cases[2:4]} pour {f.name}, dont le statut est {list(st)}")

# Tous les textes.
ecarts = collections.defaultdict(lambda: collections.defaultdict(list))
liens = 0
textes = sorted([*RACINE.glob("*.md"), *(RACINE / "enquetes").glob("*.md")])
for f in textes:
    t = f.read_text(encoding="utf-8")
    ou = f.relative_to(RACINE).as_posix()
    for m in re.findall(r"\{\{\w*\}\}", t):
        erreurs.append(f"{ou} : renvoi {m} non développé")
    for cible in INTERNE.findall(t):
        if not (f.parent / cible).exists():
            erreurs.append(f"{ou} : lien vers {cible}, qui n'existe pas")
    reste = RAYONS.sub("", t)
    for cle in re.findall(r"https://rayons\.kenoseme\.fr/lire/([^\s)]{0,40})", reste):
        erreurs.append(f"{ou} : lien mal formé vers {cle}")
    for libelle, cle, page, passage, entiere in RAYONS.findall(t):
        liens += 1
        if not passage and not entiere:
            erreurs.append(f"{ou} : [{libelle}] ne dit pas quel passage ouvrir")
        m = re.search(r"fichier p\. (\d+)", libelle)
        if m:
            if m.group(1) != page:
                erreurs.append(f"{ou} : [{libelle}] ouvre la page {page} du fichier")
            continue
        m = re.search(r"(?:\bp\. |PMSW |RLT |SWS |(?:EP|NEM|LF|W) \d+(?:/\d+)?:)(\d+)", libelle)
        if m:
            ecarts[cle][int(page) - int(m.group(1))].append(f"{ou} [{libelle}]")
for cle, par_ecart in ecarts.items():
    if len(par_ecart) > 1 and not set(par_ecart) <= ECARTS_MULTIPLES.get(cle, set()):
        detail = " ; ".join(f"{e:+d} : {v[0]}" for e, v in sorted(par_ecart.items()))
        erreurs.append(f"{cle} : pages imprimées et pages du fichier en désaccord ({detail})")

# Les noms Lean cités dans la carte et le lexique.
for nom_fichier in ("CARTE.md", "LEXIQUE.md"):
    for nom in re.findall(r"`([\w']+)`", (RACINE / nom_fichier).read_text(encoding="utf-8")):
        if nom not in tous:
            erreurs.append(f"{nom_fichier} : {nom} n'est déclaré dans aucun fichier Lean")

if erreurs:
    print("\n".join(erreurs))
    sys.exit(1)
print(f"{len(fichiers)} enquêtes, {len(textes)} textes, {liens} liens vers la bibliothèque, "
      f"{len(noms)} fichiers Lean : rien à signaler.")
