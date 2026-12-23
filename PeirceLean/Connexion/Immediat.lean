import PeirceLean.Connexion.PlacePotentielle

/-!
  La connexion immédiate. Enquête E010, règle (2) de CP 4.642.

  En 1892, Peirce dit que deux états sont immédiatement liés quand, dans l'un, l'autre est
  « ipso facto present in a reduced degree » (CP 6.131). En 1908, il dit que, pour expliquer
  « immediate connection », il est poussé à introduire l'idée du temps (CP 4.642, PMSW 215).

  On traduit ainsi : deux individus sont immédiatement liés s'ils se confondent en partie,
  c'est-à-dire si le degré de vérité de « x = y » n'est pas nul. Quand les degrés de vérité sont
  des parties du temps, cela veut dire qu'ils ne font qu'un pendant quelque temps.
-/

open TopologicalSpace

namespace Immediat

open Fusion Cohesion

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Deux individus sont immédiatement liés s'ils se confondent en partie. -/
def Lies (I : Identite H A) (x y : A) : Prop := I.eg x y ≠ ⊥

/-- Ils sont liés de proche en proche s'il y a de l'un à l'autre une suite finie d'individus,
chacun immédiatement lié au suivant. -/
def DeProcheEnProche (I : Identite H A) (x y : A) : Prop := Relation.ReflTransGen (Lies I) x y

theorem lies_symm (I : Identite H A) {x y : A} (h : Lies I x y) : Lies I y x := by
  show I.eg y x ≠ ⊥
  rw [I.symm y x]
  exact h

/-- Quand les degrés de vérité sont des parties du temps, être immédiatement liés veut dire ne
faire qu'un à quelque moment, et donc pendant quelque temps, puisque ces parties sont ouvertes. -/
theorem lies_ssi_un_moment {T : Type*} [TopologicalSpace T] (I : Identite (Opens T) A)
    (x y : A) : Lies I x y ↔ ∃ t, t ∈ I.eg x y :=
  Opens.ne_bot_iff_nonempty _

/-- Dans une répartition sans reste et sans partage, deux individus liés de proche en proche vont
du même côté, dès que les degrés de vérité sont d'un seul tenant. -/
theorem meme_cote (I : Identite H A)
    (hH : ∀ u v : H, u ⊔ v = ⊤ → u ⊓ v = ⊥ → u = ⊤ ∨ v = ⊤) {P Q : A → H}
    (hP : Respecte I P) (htop : ∀ x, P x ⊔ Q x = ⊤) (hbot : ∀ x, P x ⊓ Q x = ⊥) {x y : A}
    (hxy : DeProcheEnProche I x y) (hx : P x = ⊤) : P y = ⊤ := by
  change Relation.ReflTransGen (Lies I) x y at hxy
  induction hxy with
  | refl => exact hx
  | @tail b c _ hbc ih =>
    have hbc' : I.eg b c ≠ ⊥ := hbc
    rcases hH _ _ (htop c) (hbot c) with h | h
    · exact h
    · have h1 : I.eg b c ≤ P c := by
        have h2 := hP b c
        rwa [ih, top_inf_eq] at h2
      have h3 := hbot c
      rw [h, inf_top_eq] at h3
      rw [h3] at h1
      exact absurd (le_bot_iff.mp h1) hbc'

/-- **Ne pas pouvoir être coupé, c'est être immédiatement lié de proche en proche.** Une
collection est indivisible si et seulement si deux conditions sont remplies : les degrés de vérité
sont d'un seul tenant, et deux individus quelconques sont liés de proche en proche.

La première condition porte sur le temps, et non sur la ligne. C'est le cercle que Peirce craint
en 1908 : définir la continuité par la connexion immédiate, et celle-ci par le temps, qui est
lui-même continu. -/
theorem indivisible_ssi_lies [Nontrivial H] [Nonempty A] (I : Identite H A) :
    Indivisible I ↔
      (∀ u v : H, u ⊔ v = ⊤ → u ⊓ v = ⊥ → u = ⊤ ∨ v = ⊤) ∧ ∀ x y, DeProcheEnProche I x y := by
  classical
  constructor
  · intro hI
    refine ⟨indivisible_connexe I hI, fun x y => ?_⟩
    have pas : ∀ a b, DeProcheEnProche I x a → I.eg a b ≠ ⊥ → DeProcheEnProche I x b := by
      intro a b ha hab
      show Relation.ReflTransGen (Lies I) x b
      exact Relation.ReflTransGen.tail ha hab
    have hP : Respecte I (fun z => if DeProcheEnProche I x z then ⊤ else ⊥) := by
      intro a b
      show (if DeProcheEnProche I x a then (⊤ : H) else ⊥) ⊓ I.eg a b ≤
        if DeProcheEnProche I x b then ⊤ else ⊥
      by_cases ha : DeProcheEnProche I x a
      · by_cases hab : I.eg a b = ⊥
        · rw [hab, inf_bot_eq]
          exact bot_le
        · rw [ite_eq_left (pas a b ha hab)]
          exact le_top
      · rw [ite_eq_right ha, bot_inf_eq]
        exact bot_le
    have hQ : Respecte I (fun z => if DeProcheEnProche I x z then ⊥ else ⊤) := by
      intro a b
      show (if DeProcheEnProche I x a then (⊥ : H) else ⊤) ⊓ I.eg a b ≤
        if DeProcheEnProche I x b then ⊥ else ⊤
      by_cases hb : DeProcheEnProche I x b
      · by_cases hab : I.eg a b = ⊥
        · rw [hab, inf_bot_eq]
          exact bot_le
        · have hba : I.eg b a ≠ ⊥ := lies_symm I hab
          rw [ite_eq_left (pas b a hb hba), bot_inf_eq]
          exact bot_le
      · rw [ite_eq_right hb]
        exact le_top
    rcases hI _ _ hP hQ (fun z => by by_cases h : DeProcheEnProche I x z <;> simp [h])
      (fun z => by by_cases h : DeProcheEnProche I x z <;> simp [h]) with h | h
    · by_contra hxy
      have h1 : (if DeProcheEnProche I x y then (⊤ : H) else ⊥) = ⊤ := h y
      rw [ite_eq_right hxy] at h1
      exact bot_ne_top h1
    · have hxx : DeProcheEnProche I x x := Relation.ReflTransGen.refl
      have h1 : (if DeProcheEnProche I x x then (⊥ : H) else ⊤) = ⊤ := h x
      rw [ite_eq_left hxx] at h1
      exact absurd h1 bot_ne_top
  · rintro ⟨hH, hI⟩ P Q hP hQ htop hbot
    obtain ⟨a⟩ := ‹Nonempty A›
    rcases hH _ _ (htop a) (hbot a) with h | h
    · exact Or.inl fun x => meme_cote I hH hP htop hbot (hI a x) h
    · exact Or.inr fun x => meme_cote I hH hQ (fun z => (sup_comm _ _).trans (htop z))
        (fun z => (inf_comm _ _).trans (hbot z)) (hI a x) h

/-! ### Ce que cela sépare de la ligne de l'analyse -/

/-- Quand les individus sont tous distincts les uns des autres, aucun n'est lié à un autre, ni
immédiatement, ni de proche en proche. -/
theorem distincts_jamais_lies (I : Identite H A) (hd : ∀ x y, x ≠ y → I.eg x y = ⊥) {x y : A}
    (h : DeProcheEnProche I x y) : x = y := by
  change Relation.ReflTransGen (Lies I) x y at h
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    by_contra hxc
    have hbc' : I.eg b c ≠ ⊥ := hbc
    exact hbc' (hd b c fun h => hxc (ih.trans h))

/-- L'identité ordinaire, qui n'a que deux degrés : deux individus sont identiques, ou bien ils
ne le sont pas. -/
def ordinaire (A : Type*) : Identite Prop A where
  eg x y := x = y
  refl _ := eq_true rfl
  symm _ _ := propext eq_comm
  trans a b c := by
    show a = b ∧ b = c → a = c
    exact fun h => h.1.trans h.2

/-- C'est le cas de la ligne de l'analyse : aucun de ses points n'est immédiatement lié à un
autre. Si voisins qu'on les prenne, il n'y a pas entre eux de connexion immédiate. -/
theorem ligne_de_l_analyse_sans_lien {x y : ℝ} (h : DeProcheEnProche (ordinaire ℝ) x y) :
    x = y :=
  distincts_jamais_lies (ordinaire ℝ) (fun _ _ hxy => eq_false hxy) h

/-! ### Ce que cela sépare des infinitésimaux -/

/-- Si « être immédiatement lié » passait toujours d'un individu au suivant, être liés de proche
en proche serait la même chose qu'être immédiatement liés. -/
theorem lies_de_proche [Nontrivial H] (I : Identite H A)
    (htrans : ∀ x y z, Lies I x y → Lies I y z → Lies I x z) {a b : A}
    (h : DeProcheEnProche I a b) : Lies I a b := by
  change Relation.ReflTransGen (Lies I) a b at h
  induction h with
  | refl =>
    show I.eg a a ≠ ⊥
    rw [I.refl]
    exact top_ne_bot
  | @tail b c _ hbc ih => exact htrans a b c ih hbc

/-- **Une proximité transitive ne soude rien.** En 1892, est immédiatement perçu ce qui est à une
distance infinitésimale, et la somme de deux infinitésimaux est encore infinitésimale (CP 6.111).
Si la connexion immédiate passait ainsi de proche en proche, la collection se couperait, à moins
que tous ses individus soient immédiatement liés les uns aux autres. -/
theorem proximite_transitive_se_coupe [Nontrivial H] (I : Identite H A)
    (htrans : ∀ x y z, Lies I x y → Lies I y z → Lies I x z) {a b : A} (hab : ¬ Lies I a b) :
    ¬ Indivisible I := by
  intro hI
  have : Nonempty A := ⟨a⟩
  exact hab (lies_de_proche I htrans (((indivisible_ssi_lies I).mp hI).2 a b))

/-! ### Sur la ligne qu'on ne peut pas couper -/

section Ligne

universe u

variable {H A : Type u} [HeytingAlgebra H] [AddGroup A]

/-- Sur une ligne cohésive, tous les points sont liés de proche en proche. -/
theorem ligne_liee (L : PlacePotentielle.LigneCohesive H A) (x y : A) :
    DeProcheEnProche L.identite x y := by
  have : Nontrivial H := ⟨⊥, ⊤, L.distinguer⟩
  have : Nonempty A := ⟨0⟩
  exact ((indivisible_ssi_lies L.identite).mp (PlacePotentielle.indivisible L)).2 x y

/-- Mais la connexion immédiate n'y est pas transitive : il y a deux points pleinement distincts,
et un troisième qui est immédiatement lié à chacun d'eux. -/
theorem lien_non_transitif (L : PlacePotentielle.LigneCohesive H A) :
    ∃ x y z, Lies L.identite x z ∧ Lies L.identite z y ∧ L.identite.eg x y = ⊥ := by
  obtain ⟨y, hy, -⟩ := L.place {0} ∅ (fun _ _ b hb => absurd hb (Finset.notMem_empty b))
  obtain ⟨z, h1, h2⟩ := L.relier 0 y
  exact ⟨0, y, z, h1, h2,
    PlacePotentielle.marques_distinctes L (hy 0 (Finset.mem_singleton_self 0))⟩

end Ligne

end Immediat
