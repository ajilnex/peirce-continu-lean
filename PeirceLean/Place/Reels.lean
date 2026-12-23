import Mathlib

/-!
  Ce que la ligne de l'analyse a déjà, et ce que Peirce en dit. Enquêtes E011 et E012.
-/

namespace Place

/-- NEM 3:95 : quand on sépare en son milieu la ligne de l'analyse, l'une des deux parties a un
point extrême, et l'autre n'en a pas. Peirce a raison. -/
theorem reels_coupure_dissymetrique {A : Set ℝ} (h0 : A.Nonempty) (h1 : Aᶜ.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ Aᶜ, a < b) :
    ((∃ m, IsGreatest A m) ∧ ¬ ∃ m, IsLeast Aᶜ m) ∨
      ((¬ ∃ m, IsGreatest A m) ∧ ∃ m, IsLeast Aᶜ m) := by
  obtain ⟨b0, hb0⟩ := h1
  have hbdd : BddAbove A := ⟨b0, fun a ha => (h a ha b0 hb0).le⟩
  by_cases hs : sSup A ∈ A
  · refine Or.inl ⟨⟨sSup A, hs, fun a ha => le_csSup hbdd ha⟩, ?_⟩
    rintro ⟨m, hm1, hm2⟩
    have h2 : sSup A < m := h _ hs m hm1
    by_cases hc : (sSup A + m) / 2 ∈ A
    · have h3 := le_csSup hbdd hc
      linarith
    · have h3 : m ≤ (sSup A + m) / 2 := mem_lowerBounds.mp hm2 _ hc
      linarith
  · refine Or.inr ⟨?_, sSup A, hs, fun b hb => csSup_le h0 fun a ha => (h a ha b hb).le⟩
    rintro ⟨m, hm1, hm2⟩
    have h2 : m < sSup A := h m hm1 _ hs
    by_cases hc : (m + sSup A) / 2 ∈ A
    · have h3 : (m + sSup A) / 2 ≤ m := mem_upperBounds.mp hm2 _ hc
      linarith
    · have h3 : sSup A ≤ (m + sSup A) / 2 := csSup_le h0 fun a ha => (h a ha _ hc).le
      linarith

/-- Tout segment ouvert de ℝ est semblable à ℝ. La réflexivité, entendue des segments, ne
distingue donc pas encore un continu de Peirce de la ligne de l'analyse. -/
theorem reels_segments_semblables {a b : ℝ} (h : a < b) : Nonempty (ℝ ≃o Set.Ioo a b) := by
  have hd : 0 < b - a := by linarith
  let f : Set.Ioo (-1 : ℝ) 1 → Set.Ioo a b := fun x =>
    ⟨(a + b) / 2 + (b - a) / 2 * x.1, by
      obtain ⟨h1, h2⟩ := x.2
      constructor <;> nlinarith⟩
  have hf : StrictMono f := fun x y hxy => by
    have h' : x.1 < y.1 := hxy
    show (a + b) / 2 + (b - a) / 2 * x.1 < (a + b) / 2 + (b - a) / 2 * y.1
    nlinarith
  have hs : Function.Surjective f := fun y => by
    obtain ⟨h1, h2⟩ := y.2
    have ht : (2 * y.1 - (a + b)) / (b - a) * (b - a) = 2 * y.1 - (a + b) :=
      div_mul_cancel₀ _ hd.ne'
    refine ⟨⟨(2 * y.1 - (a + b)) / (b - a), ?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hd]
      linarith
    · rw [div_lt_iff₀ hd]
      linarith
    · apply Subtype.ext
      show (a + b) / 2 + (b - a) / 2 * ((2 * y.1 - (a + b)) / (b - a)) = y.1
      linear_combination (1 / 2 : ℝ) * ht
  exact ⟨(orderIsoIooNegOneOne ℝ).trans (hf.orderIsoOfSurjective f hs)⟩

end Place
