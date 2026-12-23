import PeirceLean.Connexion.Cohesion

/-!
  Répartir les individus d'une collection en deux demeures. Enquêtes E012 et E013.

  Peirce définit une collection « supermultitudineuse » par ceci : elle n'a pas plus de
  manières de répartir ses individus en deux demeures (« into two abodes ») qu'elle n'a
  d'individus (NEM 3:86). Une manière de répartir est prise ici au pied de la lettre : chaque
  individu va dans l'une ou dans l'autre demeure, aucun dans les deux.
-/

namespace Repartitions

open Fusion Cohesion

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Une manière de répartir les individus en deux demeures, sans reste et sans partage. -/
structure Repartition (I : Identite H A) where
  dedans : A → H
  dehors : A → H
  respecte_dedans : Respecte I dedans
  respecte_dehors : Respecte I dehors
  sans_reste : ∀ x, dedans x ⊔ dehors x = ⊤
  sans_partage : ∀ x, dedans x ⊓ dehors x = ⊥

theorem egales {I : Identite H A} {r s : Repartition I} (h1 : r.dedans = s.dedans)
    (h2 : r.dehors = s.dehors) : r = s := by
  obtain ⟨d1, e1, p1, p2, p3, p4⟩ := r
  obtain ⟨d2, e2, q1, q2, q3, q4⟩ := s
  have h1' : d1 = d2 := h1
  have h2' : e1 = e2 := h2
  subst h1'
  subst h2'
  rfl

/-- Tous les individus dans la première demeure. -/
def toutDedans (I : Identite H A) : Repartition I where
  dedans _ := ⊤
  dehors _ := ⊥
  respecte_dedans _ _ := le_top
  respecte_dehors _ _ := inf_le_left
  sans_reste _ := top_sup_eq _
  sans_partage _ := inf_bot_eq _

/-- Tous les individus dans la seconde demeure. -/
def toutDehors (I : Identite H A) : Repartition I where
  dedans _ := ⊥
  dehors _ := ⊤
  respecte_dedans _ _ := inf_le_left
  respecte_dehors _ _ := le_top
  sans_reste _ := sup_top_eq _
  sans_partage _ := bot_inf_eq _

/-- Une collection qu'on ne peut pas couper n'a que deux répartitions : tout d'un côté, ou
tout de l'autre. -/
theorem deux_repartitions {I : Identite H A} (hI : Indivisible I) (r : Repartition I) :
    r = toutDedans I ∨ r = toutDehors I := by
  rcases hI r.dedans r.dehors r.respecte_dedans r.respecte_dehors r.sans_reste r.sans_partage
    with h | h
  · left
    have h2 : ∀ x, r.dehors x = ⊥ := by
      intro x
      have h3 := r.sans_partage x
      rwa [h x, top_inf_eq] at h3
    exact egales (funext h) (funext h2)
  · right
    have h2 : ∀ x, r.dedans x = ⊥ := by
      intro x
      have h3 := r.sans_partage x
      rwa [h x, inf_top_eq] at h3
    exact egales (funext h2) (funext h)

/-- La condition du manuscrit 28 suit de l'impossibilité de couper : dès qu'une collection
indivisible a deux individus, elle a au moins autant d'individus que de répartitions. -/
theorem cohesion_donne_la_condition {I : Identite H A} (hI : Indivisible I) {a b : A}
    (hab : a ≠ b) : ∃ f : A → Repartition I, Function.Surjective f := by
  classical
  refine ⟨fun x => if x = a then toutDedans I else toutDehors I, fun r => ?_⟩
  rcases deux_repartitions hI r with h | h
  · refine ⟨a, ?_⟩
    rw [h]
    exact ite_eq_left rfl
  · refine ⟨b, ?_⟩
    rw [h]
    exact ite_eq_right (Ne.symm hab)

/-- L'inférence de Peirce, lue avec les répartitions : si une collection a autant d'individus
que de répartitions en deux demeures, ses individus ne sont pas tous distincts. -/
theorem repartitions_forcent_fusion [Nontrivial H] (I : Identite H A)
    (f : A → Repartition I) (hf : Function.Surjective f) : ∃ a b, a ≠ b ∧ I.eg a b ≠ ⊥ := by
  classical
  by_contra hno
  have hno' : ∀ x y, x ≠ y → I.eg x y = ⊥ := by
    intro x y hxy
    by_contra h
    exact hno ⟨x, y, hxy, h⟩
  have hresp : ∀ P : A → H, Respecte I P := by
    intro P x y
    by_cases hxy : x = y
    · subst hxy
      exact inf_le_left
    · rw [hno' x y hxy, inf_bot_eq]
      exact bot_le
  let r : Set A → Repartition I := fun S =>
    { dedans := fun x => if x ∈ S then ⊤ else ⊥
      dehors := fun x => if x ∈ S then ⊥ else ⊤
      respecte_dedans := hresp _
      respecte_dehors := hresp _
      sans_reste := fun x => by by_cases h : x ∈ S <;> simp [h]
      sans_partage := fun x => by by_cases h : x ∈ S <;> simp [h] }
  obtain ⟨S, hS⟩ : ∃ S : Set A, ∀ x, x ∈ S ↔ (f x).dedans x ≠ ⊤ :=
    ⟨{x | (f x).dedans x ≠ ⊤}, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := hf (r S)
  have h1 : (f a).dedans a = if a ∈ S then ⊤ else ⊥ :=
    congrFun (congrArg Repartition.dedans ha) a
  by_cases h : a ∈ S
  · rw [ite_eq_left h] at h1
    exact (hS a).mp h h1
  · rw [ite_eq_right h] at h1
    apply h
    rw [hS a, h1]
    exact bot_ne_top

/-- La réciproque est fausse : la condition du manuscrit 28 ne suffit pas à la cohésion. Les
nombres indéterminés la remplissent, et pourtant on les sépare en deux groupes, sans reste et
sans partage. -/
theorem condition_sans_cohesion :
    (∃ f : (ℕ → ℕ) → Repartition indetermines, Function.Surjective f) ∧
      ¬ Indivisible indetermines := by
  constructor
  · obtain ⟨f, hf⟩ := indetermines_aussi_multitudinaires
    have hc : ∀ P : SousCollection indetermines,
        Respecte indetermines (fun x => (P.1 x)ᶜ) := by
      rintro P x y n ⟨h1, h2⟩
      have h3 : n ∈ indetermines.eg y x := by
        rw [indetermines.symm y x]
        exact h2
      show n ∈ (P.1 y)ᶜ
      rw [Set.mem_compl_iff]
      intro h4
      exact (Set.mem_compl_iff _ _).mp h1 (P.2 y x ⟨h4, h3⟩)
    refine ⟨fun x => ⟨(f x).1, fun y => ((f x).1 y)ᶜ, (f x).2, hc (f x),
      fun _ => sup_compl_eq_top, fun _ => inf_compl_self _⟩, fun r => ?_⟩
    obtain ⟨x, hx⟩ := hf ⟨r.dedans, r.respecte_dedans⟩
    have h1 : (f x).1 = r.dedans := by rw [hx]
    refine ⟨x, egales h1 (funext fun y => ?_)⟩
    show ((f x).1 y)ᶜ = r.dehors y
    rw [h1]
    exact (IsCompl.of_eq (r.sans_partage y) (r.sans_reste y)).compl_eq
  · intro h
    rcases h (fun _ => {0}) (fun _ => {0}ᶜ) (fun _ _ => inf_le_left) (fun _ _ => inf_le_left)
      (fun _ => sup_compl_eq_top) (fun _ => inf_compl_self _) with h1 | h1
    · have h2 : ({0} : Set ℕ) = ⊤ := h1 fun _ => 0
      have h3 : (1 : ℕ) ∈ ({0} : Set ℕ) := by
        rw [h2]
        trivial
      exact one_ne_zero (Set.mem_singleton_iff.mp h3)
    · have h2 : ({0}ᶜ : Set ℕ) = ⊤ := h1 fun _ => 0
      have h3 : (0 : ℕ) ∈ ({0}ᶜ : Set ℕ) := by
        rw [h2]
        trivial
      exact (Set.mem_compl_iff _ _).mp h3 (Set.mem_singleton 0)

end Repartitions
