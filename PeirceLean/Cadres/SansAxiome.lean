/-!
  Ce qui vaut dans tous les cadres. Enquête E015.

  La bibliothèque Mathlib admet le tiers exclu et l'axiome du choix. Ce fichier s'en passe : il
  n'importe rien, et aucune de ses preuves n'emploie d'axiome. Elles ne suivent que les règles de
  la logique intuitionniste, celle qui ne suppose pas le tiers exclu. Le contrôle automatique
  (`scripts/Axiomes.lean`) le vérifie à chaque envoi.

  Les textes de Peirce rendus ici :
  - NEM 3:95 (manuscrit 28) : on ne peut pas couper un continu en séparant ses points.
  - CP 3.568 (1900) : les points non déterminés « are all exactly alike » ; ils ne peuvent pas être
    distingués par une correspondance avec un système de grandeurs assignables.
  - CP 6.168 (1903) : ou bien la ligne n'a pas de points, ou bien le tiers exclu ne vaut pas pour eux.
  - PMSW 214 (1908) : « no collection of points, each distinct from every other, can make up a line ».
  - Manuscrit 144 (vers 1900), dans Schmidt 2020, p. 65 : « in order to make up a continuum, two
    continua must have something in common ».
-/

namespace SansAxiome

universe u v

variable {A : Type u} {B : Type v}

/-! ### Les définitions -/

/-- Une qualité tranche si, de chaque individu, elle vaut ou ne vaut pas. -/
def Tranche (P : A → Prop) : Prop := ∀ x, P x ∨ ¬ P x

/-- On ne peut pas couper la collection avec les qualités admises : chacune vaut de tous les
individus, ou d'aucun. -/
def IndivisiblePour (Admise : (A → Prop) → Prop) : Prop :=
  ∀ P, Admise P → (∀ x, P x) ∨ ∀ x, ¬ P x

/-- Deux individus sont exactement semblables, pour les qualités admises, si aucune d'elles ne
les distingue. -/
def SemblablesPour (Admise : (A → Prop) → Prop) (x y : A) : Prop :=
  ∀ P, Admise P → (P x ↔ P y)

/-- On ne peut pas couper la collection, tout court : on admet toutes les qualités qui
tranchent. -/
def Indivisible (A : Type u) : Prop := IndivisiblePour (Tranche (A := A))

/-- Les individus sont distincts : de deux individus, ou bien c'est le même, ou bien non. -/
def Distincts (A : Type u) : Prop := ∀ x y : A, x = y ∨ ¬ x = y

/-! ### Ne pas pouvoir couper, c'est être fait d'individus exactement semblables -/

/-- Pour des qualités qui tranchent, « on ne peut pas couper » et « les individus sont tous
exactement semblables » sont le même énoncé. -/
theorem indivisible_ssi_semblables {Admise : (A → Prop) → Prop}
    (h : ∀ P, Admise P → Tranche P) (a : A) :
    IndivisiblePour Admise ↔ ∀ x y, SemblablesPour Admise x y := by
  constructor
  · intro hi x y P hP
    cases hi P hP with
    | inl h1 => exact ⟨fun _ => h1 y, fun _ => h1 x⟩
    | inr h1 => exact ⟨fun h2 => absurd h2 (h1 x), fun h2 => absurd h2 (h1 y)⟩
  · intro hs P hP
    cases h P hP a with
    | inl h1 => exact Or.inl fun x => (hs a x P hP).mp h1
    | inr h1 => exact Or.inr fun x h2 => h1 ((hs a x P hP).mpr h2)

/-! ### Ce que cela fait aux individus -/

/-- Aucune correspondance avec des individus distincts ne distingue deux individus d'une
collection qu'on ne peut pas couper. -/
theorem correspondance_constante (h : Indivisible A) (d : Distincts B) (f : A → B) (x y : A) :
    f x = f y := by
  cases h (fun z => f z = f y) (fun z => d (f z) (f y)) with
  | inl h1 => exact h1 x
  | inr h1 => exact absurd rfl (h1 y)

/-- Si la collection ne peut pas être coupée et si ses individus sont distincts, elle n'en a
qu'un. -/
theorem un_seul (h : Indivisible A) (d : Distincts A) (x y : A) : x = y :=
  correspondance_constante h d (fun z => z) x y

/-- Le tiers exclu échoue pour « être y », pris de la collection en général. -/
theorem tiers_exclu_echoue (h : Indivisible A) {x y : A} (hxy : ¬ x = y) :
    ¬ ∀ z : A, z = y ∨ ¬ z = y := by
  intro h1
  cases h (fun z => z = y) h1 with
  | inl h2 => exact hxy (h2 x)
  | inr h2 => exact h2 y rfl

/-- Mais il n'est jamais réfuté d'un individu donné. L'exception est générale : on ne peut la
désigner nulle part. -/
theorem jamais_sur_un_individu (P : A → Prop) (x : A) : ¬ ¬ (P x ∨ ¬ P x) :=
  fun h => h (Or.inr fun h1 => h (Or.inl h1))

/-- Si le tiers exclu vaut de tout énoncé, une collection qu'on ne peut pas couper n'a qu'un
individu. En logique classique, il faut donc restreindre les qualités admises. -/
theorem avec_le_tiers_exclu (em : ∀ p : Prop, p ∨ ¬ p) (h : Indivisible A) (x y : A) : x = y :=
  un_seul h (fun z w => em (z = w)) x y

/-- La troisième façon d'être distinct, selon Peirce (CP 3.568) : correspondre un à un à des
individus distincts. -/
theorem distincts_par_correspondance (d : Distincts B) (f : A → B)
    (hf : ∀ x y, f x = f y → x = y) : Distincts A := by
  intro x y
  cases d (f x) (f y) with
  | inl h => exact Or.inl (hf x y h)
  | inr h => exact Or.inr fun e => h (congrArg f e)

/-- Une ligne où l'on peut toujours dire, de deux points, lequel vient avant l'autre, ou que
c'est le même, se coupe dès qu'elle a deux points. -/
theorem pas_d_ordre_tranche (h : Indivisible A) (avant : A → A → Prop) (irr : ∀ x, ¬ avant x x)
    (tri : ∀ x y, avant x y ∨ x = y ∨ avant y x) (x y : A) : x = y := by
  refine un_seul h (fun z w => ?_) x y
  cases tri z w with
  | inl h1 => exact Or.inr fun e => irr w (e ▸ h1)
  | inr h1 =>
    cases h1 with
    | inl h2 => exact Or.inl h2
    | inr h2 => exact Or.inr fun e => irr w (e ▸ h2)

/-! ### Faire un continu avec deux -/

/-- Deux parties qu'on ne peut pas couper, et qui ont un individu en commun, font ensemble une
collection qu'on ne peut pas couper. -/
theorem jonction {U V : A → Prop} (hU : Indivisible {x // U x}) (hV : Indivisible {x // V x})
    (c : A) (hc : U c) (hc' : V c) (tout : ∀ x, U x ∨ V x) : Indivisible A := by
  intro P hP
  cases hU (fun x => P x.1) (fun x => hP x.1) with
  | inl h1 =>
    cases hV (fun x => P x.1) (fun x => hP x.1) with
    | inl h2 => exact Or.inl fun x => (tout x).elim (fun h => h1 ⟨x, h⟩) fun h => h2 ⟨x, h⟩
    | inr h2 => exact absurd (h1 ⟨c, hc⟩) (h2 ⟨c, hc'⟩)
  | inr h1 =>
    cases hV (fun x => P x.1) (fun x => hP x.1) with
    | inl h2 => exact absurd (h2 ⟨c, hc'⟩) (h1 ⟨c, hc⟩)
    | inr h2 => exact Or.inr fun x => (tout x).elim (fun h => h1 ⟨x, h⟩) fun h => h2 ⟨x, h⟩

/-- Si deux parties non vides font ensemble une collection qu'on ne peut pas couper, il est
impossible qu'elles n'aient rien en commun. -/
theorem quelque_chose_en_commun (h : Indivisible A) {U V : A → Prop} (tout : ∀ x, U x ∨ V x)
    {a b : A} (ha : U a) (hb : V b) : ¬ ∀ x, ¬ (U x ∧ V x) := by
  intro h1
  have hU : Tranche U := fun x =>
    (tout x).elim Or.inl fun hv => Or.inr fun hu => h1 x ⟨hu, hv⟩
  cases h U hU with
  | inl h2 => exact h1 b ⟨h2 b, hb⟩
  | inr h2 => exact h2 a ha

/-! ### Réunir des qualités, et opposer des contraires (enquête E021)

`tient q x` est la réponse à la question « x entre-t-elle dans la réunion dont q est la qualité ? ».
Les réponses possibles forment une collection quelconque `R`. -/

/-- Théorème de Lawvere (1969), pour une famille de réunions admises. Si chaque réunion admise a sa
qualité, toute opération sur les réponses qui reste admise laisse une réponse inchangée. -/
theorem reponse_inchangee {Q : Type u} {R : Type v} (tient : Q → Q → R)
    (Admise : (Q → R) → Prop) (tout : ∀ C, Admise C → ∃ q, ∀ x, tient q x = C x) (f : R → R)
    (diagonale : Admise fun x => f (tient x x)) : ∃ r, f r = r :=
  match tout _ diagonale with
  | ⟨q, hq⟩ => ⟨tient q q, (hq q).symm⟩

/-- Si aucune réponse n'est sa propre contraire, il y a toujours une réunion sans qualité. -/
theorem reunion_sans_qualite {Q : Type u} {R : Type v} (tient : Q → Q → R) (contraire : R → R)
    (h : ∀ r, ¬ contraire r = r) : ∃ C : Q → R, ∀ q, ¬ ∀ x, tient q x = C x :=
  ⟨fun x => contraire (tient x x), fun q hq => h _ (hq q).symm⟩

/-- Le même fait pour le oui et le non, sans supposer que toute question ait une réponse. -/
theorem reunion_sans_qualite_oui_non {Q : Type u} (tient : Q → Q → Prop) :
    ∃ C : Q → Prop, ∀ q, ¬ ∀ x, tient q x ↔ C x :=
  ⟨fun x => ¬ tient x x, fun q hq =>
    have h : ¬ tient q q := fun hqq => (hq q).mp hqq hqq
    h ((hq q).mpr h)⟩

end SansAxiome
