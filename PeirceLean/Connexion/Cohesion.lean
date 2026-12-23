import PeirceLean.Identite.Fusion

/-!
  Ce que l'impossibilité de couper impose à l'identité des points. Enquête E012.
-/

namespace Cohesion

open Fusion

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Une collection à identité graduée est indivisible si on ne peut pas la répartir en deux
sous-collections, sans reste et sans partage, à moins que l'une des deux soit tout. -/
def Indivisible (I : Identite H A) : Prop :=
  ∀ P Q : A → H, Respecte I P → Respecte I Q → (∀ x, P x ⊔ Q x = ⊤) → (∀ x, P x ⊓ Q x = ⊥) →
    (∀ x, P x = ⊤) ∨ ∀ x, Q x = ⊤

/-- Une collection indivisible n'est pas faite d'individus distincts : s'il y a au moins deux
individus, il y en a deux qui ne sont pas distincts l'un de l'autre. -/
theorem cohesion_force_fusion [Nontrivial H] (I : Identite H A) (hI : Indivisible I) {a b : A}
    (hab : a ≠ b) : ∃ x y, x ≠ y ∧ I.eg x y ≠ ⊥ := by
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
  rcases hI (fun x => if x = a then ⊤ else ⊥) (fun x => if x = a then ⊥ else ⊤)
    (hresp _) (hresp _) (fun x => by by_cases h : x = a <;> simp [h])
    (fun x => by by_cases h : x = a <;> simp [h]) with h | h
  · have h1 : (if b = a then (⊤ : H) else ⊥) = ⊤ := h b
    rw [ite_eq_right (Ne.symm hab)] at h1
    exact bot_ne_top h1
  · have h1 : (if a = a then (⊥ : H) else ⊤) = ⊤ := h a
    rw [ite_eq_left rfl] at h1
    exact bot_ne_top h1

/-- Dans une collection indivisible qui a au moins deux individus non identiques, le tiers
exclu ne vaut pas pour l'identité : il y a deux individus dont on ne peut pas dire « ou bien
identiques, ou bien distincts ». -/
theorem cohesion_sans_tiers_exclu [Nontrivial H] (I : Identite H A) (hI : Indivisible I)
    {a b : A} (hab : I.eg a b ≠ ⊤) : ∃ x y, I.eg x y ⊔ (I.eg x y)ᶜ ≠ ⊤ := by
  by_contra hno
  have hno' : ∀ x y, I.eg x y ⊔ (I.eg x y)ᶜ = ⊤ := by
    intro x y
    by_contra h
    exact hno ⟨x, y, h⟩
  have h1 : Respecte I (fun x => I.eg a x) := fun x y => I.trans a x y
  have h2 : Respecte I (fun x => (I.eg a x)ᶜ) := by
    intro x y
    show (I.eg a x)ᶜ ⊓ I.eg x y ≤ (I.eg a y)ᶜ
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    have h3 : (I.eg a x)ᶜ ⊓ I.eg x y ⊓ I.eg a y ≤ I.eg a x := by
      refine le_trans (le_inf inf_le_right ?_) (I.trans a y x)
      rw [I.symm y x]
      exact inf_le_left.trans inf_le_right
    have h4 : (I.eg a x)ᶜ ⊓ I.eg x y ⊓ I.eg a y ≤ (I.eg a x)ᶜ := inf_le_left.trans inf_le_left
    exact (le_inf h3 h4).trans (inf_compl_self _).le
  rcases hI _ _ h1 h2 (fun x => hno' a x) (fun x => inf_compl_self _) with h | h
  · exact hab (h b)
  · have h5 : (I.eg a a)ᶜ = ⊤ := h a
    rw [I.refl, compl_top] at h5
    exact bot_ne_top h5

end Cohesion
