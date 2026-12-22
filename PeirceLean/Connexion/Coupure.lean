import Mathlib

/-!
  La coupure invisible : l'algèbre des parties ne voit pas la connexion. Enquête E010.
-/

open Set

namespace Coupure

/-- Les parties régulières d'un espace : les ouverts sans fissure ni piqûre, égaux à
l'intérieur de leur adhérence. Pour la droite, c'est une algèbre de Boole complète sans
atome : elle satisfait la règle (1), et elle n'a aucun point (E001). -/
def Partie (X : Type*) [TopologicalSpace X] := {U : Set X // interior (closure U) = U}

instance (X : Type*) [TopologicalSpace X] : LE (Partie X) := ⟨fun U V => U.1 ⊆ V.1⟩

variable {X : Type*} [TopologicalSpace X] {D : Set X}

theorem partie_ouverte (U : Partie X) : IsOpen U.1 := by
  rw [← U.2]
  exact isOpen_interior

/-- La trace d'une partie sur l'espace coupé. -/
def trace (hD : IsOpen D) (U : Partie X) : Partie D :=
  ⟨Subtype.val ⁻¹' U.1, by
    have ho : IsOpenMap (Subtype.val : D → X) := hD.isOpenMap_subtype_val
    rw [← ho.preimage_closure_eq_closure_preimage continuous_subtype_val,
      ← ho.preimage_interior_eq_interior_preimage continuous_subtype_val, U.2]⟩

/-- Le recollement : une partie de l'espace coupé redonne une partie de l'espace entier. -/
def recolle (V : Partie D) : Partie X :=
  ⟨interior (closure (Subtype.val '' V.1)), interior_closure_idem⟩

theorem trace_recolle (hD : IsOpen D) (V : Partie D) : trace hD (recolle V) = V := by
  apply Subtype.ext
  have ho : IsOpenMap (Subtype.val : D → X) := hD.isOpenMap_subtype_val
  show Subtype.val ⁻¹' (interior (closure (Subtype.val '' V.1))) = V.1
  rw [ho.preimage_interior_eq_interior_preimage continuous_subtype_val,
    ho.preimage_closure_eq_closure_preimage continuous_subtype_val,
    preimage_image_eq _ Subtype.val_injective, V.2]

theorem trace_le_iff (hD : IsOpen D) (hd : Dense D) (U V : Partie X) :
    trace hD U ≤ trace hD V ↔ U ≤ V := by
  constructor
  · intro h
    have h1 : U.1 ∩ D ⊆ V.1 := fun x hx => h (a := ⟨x, hx.2⟩) hx.1
    have h2 : U.1 ⊆ closure (U.1 ∩ D) := by
      have := hd.open_subset_closure_inter (partie_ouverte U)
      exact this
    show U.1 ⊆ V.1
    rw [← V.2]
    exact (partie_ouverte U).subset_interior_iff.mpr (h2.trans (closure_mono h1))
  · intro h x hx
    exact h hx

/-- Si D est un ouvert dense, l'espace X et l'espace coupé D ont la même algèbre de parties. -/
def coupureInvisible (hD : IsOpen D) (hd : Dense D) : Partie X ≃ Partie D where
  toFun := trace hD
  invFun := recolle
  left_inv U := by
    have h : trace hD (recolle (trace hD U)) = trace hD U := trace_recolle hD _
    apply Subtype.ext
    apply Subset.antisymm
    · exact (trace_le_iff hD hd (recolle (trace hD U)) U).mp (by rw [h]; exact fun _ hx => hx)
    · exact (trace_le_iff hD hd U (recolle (trace hD U))).mp (by rw [h]; exact fun _ hx => hx)
  right_inv V := trace_recolle hD V

/-- La droite et la droite coupée en 0 ont la même algèbre de parties ; pourtant l'une est
d'un seul tenant et l'autre non. Ce que dit la règle (2), la « connexion immédiate », ne
peut donc pas se lire dans l'algèbre des parties. -/
theorem coupure_invisible :
    (∃ e : Partie ℝ ≃ Partie {x : ℝ | x ≠ 0}, ∀ U V, e U ≤ e V ↔ U ≤ V) ∧
      IsPreconnected (univ : Set ℝ) ∧ ¬ IsPreconnected {x : ℝ | x ≠ 0} := by
  have hD : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
  have hd : Dense {x : ℝ | x ≠ 0} := dense_compl_singleton 0
  refine ⟨⟨coupureInvisible hD hd, trace_le_iff hD hd⟩, isPreconnected_univ, ?_⟩
  intro h
  have h1 : (-1 : ℝ) ∈ {x : ℝ | x ≠ 0} := by
    show (-1 : ℝ) ≠ 0
    norm_num
  have h2 : (1 : ℝ) ∈ {x : ℝ | x ≠ 0} := one_ne_zero
  exact h.Icc_subset h1 h2 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) rfl

end Coupure
