import Mathlib

/-!
  Règle (2) du continu parfait : premier test sur les continus à une dimension. Enquête E010.
-/

open Set

namespace Connexion

/-- Deux parties d'un espace ont le même mode de connexion avec le reste si une
transformation continue et réversible de l'espace entier envoie l'une sur l'autre. -/
def MemeMode {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ h : X ≃ₜ X, h '' A = B

/-- Sur la droite, deux intervalles ouverts bornés quelconques ont le même mode de
connexion : la droite n'a pas de singularité topique. -/
theorem droite_sans_singularite {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    MemeMode (Ioo a b) (Ioo c d) := by
  have hk : 0 < (d - c) / (b - a) := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨affineHomeomorph ((d - c) / (b - a)) (c - (d - c) / (b - a) * a) hk.ne', ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    show c < (d - c) / (b - a) * x + (c - (d - c) / (b - a) * a) ∧
      (d - c) / (b - a) * x + (c - (d - c) / (b - a) * a) < d
    have h1 : (d - c) / (b - a) * a < (d - c) / (b - a) * x := mul_lt_mul_of_pos_left hx1 hk
    have h2 : (d - c) / (b - a) * x < (d - c) / (b - a) * b := mul_lt_mul_of_pos_left hx2 hk
    have h3 : (d - c) / (b - a) * b - (d - c) / (b - a) * a = d - c := by
      field_simp
    constructor <;> linarith
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y - (c - (d - c) / (b - a) * a)) / ((d - c) / (b - a)), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hk]
      linarith
    · rw [div_lt_iff₀ hk]
      have h3 : (d - c) / (b - a) * b - (d - c) / (b - a) * a = d - c := by
        field_simp
      linarith
    · show (d - c) / (b - a) * ((y - (c - (d - c) / (b - a) * a)) / ((d - c) / (b - a))) +
        (c - (d - c) / (b - a) * a) = y
      rw [mul_div_cancel₀ _ hk.ne']
      ring

/-- Sur l'intervalle fermé, une partie aussi petite qu'on veut prise au bout n'a pas le même
mode de connexion qu'une partie prise au milieu : l'extrémité est une singularité topique. -/
theorem extremite_singuliere {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ¬ MemeMode {x : Icc (0 : ℝ) 1 | x.1 < ε}
      {x : Icc (0 : ℝ) 1 | 1 / 2 - ε < x.1 ∧ x.1 < 1 / 2 + ε} := by
  rintro ⟨h, hh⟩
  -- le complément de la partie du bout est d'un seul tenant
  have hA : IsPreconnected ({x : Icc (0 : ℝ) 1 | x.1 < ε}ᶜ) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have hE : (Subtype.val '' ({x : Icc (0 : ℝ) 1 | x.1 < ε}ᶜ) : Set ℝ) = Icc ε 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨not_lt.mp hx, x.2.2⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨y, h0.le.trans hy1, hy2⟩, not_lt.mpr hy1, rfl⟩
    rw [hE]
    exact isPreconnected_Icc
  -- donc son image, le complément de la partie du milieu, l'est aussi
  have hB : IsPreconnected ({x : Icc (0 : ℝ) 1 | 1 / 2 - ε < x.1 ∧ x.1 < 1 / 2 + ε}ᶜ) := by
    rw [← hh, ← image_compl_eq h.bijective]
    exact hA.image h h.continuous.continuousOn
  have hC := hB.image Subtype.val continuous_subtype_val.continuousOn
  have hz : (0 : ℝ) ∈ (Subtype.val '' ({x : Icc (0 : ℝ) 1 |
      1 / 2 - ε < x.1 ∧ x.1 < 1 / 2 + ε}ᶜ) : Set ℝ) := by
    refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_, rfl⟩
    rintro ⟨h2, -⟩
    have h2' : 1 / 2 - ε < 0 := h2
    linarith
  have hu : (1 : ℝ) ∈ (Subtype.val '' ({x : Icc (0 : ℝ) 1 |
      1 / 2 - ε < x.1 ∧ x.1 < 1 / 2 + ε}ᶜ) : Set ℝ) := by
    refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_, rfl⟩
    rintro ⟨-, h2⟩
    have h2' : (1 : ℝ) < 1 / 2 + ε := h2
    linarith
  obtain ⟨x, hx, hx'⟩ := hC.Icc_subset hz hu
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  apply hx
  show 1 / 2 - ε < x.1 ∧ x.1 < 1 / 2 + ε
  rw [hx']
  constructor <;> linarith

end Connexion
