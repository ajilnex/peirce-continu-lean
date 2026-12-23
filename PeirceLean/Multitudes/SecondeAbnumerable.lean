import Mathlib

/-!
  Peut-on ranger en ligne la seconde multitude abnumérable, celle des ensembles d'ensembles
  d'entiers ? Enquête E003.

  Peirce, 1908 (PMSW 214) : « Should further investigation prove that a second-abnumeral
  multitude can in no way be linearly arranged, my former opinion […] will need modification. »
  https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=259&passage=Should%20further%20investigation%20prove%20that%20a%20second-abnumeral%20multitude%20can%20in%20no%20way%20be%20linearly%20arranged%2C%20my%20former%20opinion%20that
-/

open MeasureTheory Set Filter
open scoped Pointwise

/-- Avec l'axiome du choix, que Mathlib suppose, oui (Zermelo 1904). -/
theorem seconde_abnumerable_ordonnable : Nonempty (LinearOrder (Set (Set ℕ))) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩

namespace SecondeAbnumerable

/-- Le cercle de longueur 1. -/
abbrev Cercle := AddCircle (1 : ℝ)

/-- La classe d'un point du cercle : tous les points qu'on en obtient par une rotation
d'angle rationnel. C'est un ensemble de points, donc un membre de la seconde multitude
abnumérable. -/
def classe (x : Cercle) : Set Cercle := {y | IsOfFinAddOrder (y - x)}

theorem mem_classe_soi (x : Cercle) : x ∈ classe x := by
  show IsOfFinAddOrder (x - x)
  rw [sub_self]
  exact IsOfFinAddOrder.zero

theorem classe_rotation {t : Cercle} (ht : IsOfFinAddOrder t) (x : Cercle) :
    classe (t + x) = classe x := by
  ext y
  constructor
  · intro h
    have h' : IsOfFinAddOrder (y - (t + x)) := h
    have h2 := h'.add ht
    have h3 : y - (t + x) + t = y - x := by abel
    rw [h3] at h2
    exact h2
  · intro h
    have h' : IsOfFinAddOrder (y - x) := h
    have h2 := h'.add ht.neg
    have h3 : y - x + -t = y - (t + x) := by abel
    rw [h3] at h2
    exact h2

/-- Les points de torsion (les angles rationnels) sont en multitude dénombrable. -/
theorem torsion_denombrable : {x : Cercle | IsOfFinAddOrder x}.Countable := by
  have h : {x : Cercle | IsOfFinAddOrder x} ⊆ ⋃ n : ℕ, {x : Cercle | (n + 1) • x = 0} := by
    intro x hx
    obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    rw [mem_iUnion]
    refine ⟨n - 1, ?_⟩
    show (n - 1 + 1) • x = 0
    rw [Nat.sub_add_cancel hn]
    exact h0
  refine Countable.mono h (countable_iUnion fun n => ?_)
  exact (AddCircle.finite_torsion (1 : ℝ) (Nat.succ_pos n)).countable

/-- Ranger en ligne les ensembles de points du cercle, c'est produire un ensemble de points
qu'on ne peut pas mesurer. Pour tout ordre total strict r sur les ensembles de points,
l'ensemble des x dont la classe précède celle de −x n'est pas mesurable. L'ensemble est
défini explicitement à partir de l'ordre, sans aucun choix. -/
theorem rangement_non_mesurable (r : Set Cercle → Set Cercle → Prop)
    (total : ∀ A B, A ≠ B → r A B ∨ r B A) (asym : ∀ A B, r A B → ¬ r B A) :
    ¬ NullMeasurableSet {x : Cercle | r (classe x) (classe (-x))} volume := by
  intro hS
  set S : Set Cercle := {x : Cercle | r (classe x) (classe (-x))} with hSdef
  -- S est invariant par toute rotation d'angle rationnel
  have hinv : ∀ t : Cercle, IsOfFinAddOrder t → t +ᵥ S = S := by
    intro t ht
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    show r (classe (-t + x)) (classe (-(-t + x))) ↔ r (classe x) (classe (-x))
    have h1 : classe (-t + x) = classe x := classe_rotation ht.neg x
    have h2 : classe (-(-t + x)) = classe (-x) := by
      have h3 : -(-t + x) = t + -x := by abel
      rw [h3]
      exact classe_rotation ht (-x)
    rw [h1, h2]
  -- donc S est négligeable ou de complément négligeable
  have hu : Tendsto (addOrderOf ∘ fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : Cercle))
      atTop atTop := by
    have h1 : (addOrderOf ∘ fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : Cercle)) =
        fun n : ℕ => n + 1 := by
      funext n
      exact AddCircle.addOrderOf_period_div (Nat.succ_pos n)
    rw [h1]
    exact tendsto_add_atTop_nat 1
  have halt := AddCircle.ae_empty_or_univ_of_forall_vadd_ae_eq_self hS (l := atTop)
    (u := fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : Cercle))
    (fun n => by
      have hfin : IsOfFinAddOrder ((((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : Cercle)) := by
        rw [← addOrderOf_pos_iff, AddCircle.addOrderOf_period_div (Nat.succ_pos n)]
        exact Nat.succ_pos n
      rw [hinv _ hfin]) hu
  -- le symétrique de S
  have hneg : volume (Neg.neg ⁻¹' S) = volume S :=
    (Measure.measurePreserving_neg (volume : Measure Cercle)).measure_preimage hS
  have hcover : (univ : Set Cercle) ⊆ S ∪ Neg.neg ⁻¹' S ∪ {x | IsOfFinAddOrder x} := by
    intro x _
    by_cases h : classe x = classe (-x)
    · right
      have h1 : x ∈ classe (-x) := by
        rw [← h]
        exact mem_classe_soi x
      have h2 : IsOfFinAddOrder (x - -x) := h1
      have h3 : x - -x = 2 • x := by
        rw [two_nsmul]
        abel
      rw [h3] at h2
      show IsOfFinAddOrder x
      rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h2 ⊢
      obtain ⟨n, hn, h0⟩ := h2
      exact ⟨n * 2, by positivity, by rw [mul_nsmul']; exact h0⟩
    · left
      rcases total _ _ h with h1 | h1
      · left
        exact h1
      · right
        show r (classe (-x)) (classe (- -x))
        rw [neg_neg]
        exact h1
  have htors : volume {x : Cercle | IsOfFinAddOrder x} = 0 := torsion_denombrable.measure_zero _
  have huniv : volume (univ : Set Cercle) = 1 := by
    rw [AddCircle.measure_univ]
    simp
  rcases halt with h | h
  · have h0 : volume S = 0 := by
      rw [measure_congr h]
      exact measure_empty
    have h1 : volume (univ : Set Cercle) ≤ 0 := by
      calc volume (univ : Set Cercle)
          ≤ volume (S ∪ Neg.neg ⁻¹' S ∪ {x : Cercle | IsOfFinAddOrder x}) := measure_mono hcover
        _ ≤ volume (S ∪ Neg.neg ⁻¹' S) + volume {x : Cercle | IsOfFinAddOrder x} :=
            measure_union_le _ _
        _ ≤ volume S + volume (Neg.neg ⁻¹' S) + volume {x : Cercle | IsOfFinAddOrder x} :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = 0 := by rw [hneg, h0, htors]; simp
    rw [huniv] at h1
    exact absurd h1 (by simp)
  · have h0 : volume S = 1 := by
      rw [measure_congr h, huniv]
    have hdisj : Disjoint S (Neg.neg ⁻¹' S) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 : r (classe (-x)) (classe (- -x)) := hx'
      rw [neg_neg] at h1
      exact asym _ _ hx h1
    have hnm : NullMeasurableSet (Neg.neg ⁻¹' S) (volume : Measure Cercle) :=
      hS.preimage (Measure.measurePreserving_neg (volume : Measure Cercle)).quasiMeasurePreserving
    have h1 : volume (S ∪ Neg.neg ⁻¹' S) = 2 := by
      rw [measure_union₀ hnm hdisj.aedisjoint, hneg, h0]
      norm_num
    have h2 : volume (S ∪ Neg.neg ⁻¹' S) ≤ 1 := by
      rw [← huniv]
      exact measure_mono (subset_univ _)
    rw [h1] at h2
    exact absurd h2 (by norm_num)

end SecondeAbnumerable
