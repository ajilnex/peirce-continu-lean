import Mathlib
import PeirceLean.Cadres.SansAxiome

/-!
  Un seul énoncé, plusieurs familles de qualités. Enquête E015.

  En logique classique, toute collection de deux individus se coupe, si l'on admet n'importe quelle
  qualité. L'énoncé « on ne peut pas couper » ne redevient intéressant que si l'on dit quelles
  qualités sont admises (`SansAxiome.IndivisiblePour`). Ce fichier montre que trois notions connues
  des mathématiques contemporaines ont cette forme. Une quatrième, celle des marques, est dans
  `PeirceLean/Cadres/Marques.lean`.
-/

open MeasureTheory Filter SansAxiome

namespace Qualites

/-! ### Qualités continues -/

/-- Si l'on n'admet que les qualités qui valent, ou ne valent pas, dans tout un voisinage, « on ne
peut pas couper » est la définition usuelle d'un espace connexe. -/
theorem continues (X : Type*) [TopologicalSpace X] :
    IndivisiblePour (fun P : X → Prop => IsClopen {x | P x}) ↔ PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h s hs
    rcases h (fun x => x ∈ s) (by simpa using hs) with h1 | h1
    · exact Or.inr (Set.eq_univ_of_forall h1)
    · exact Or.inl (Set.eq_empty_of_forall_notMem h1)
  · intro h P hP
    rcases h _ hP with h1 | h1
    · exact Or.inr (by simpa [Set.ext_iff] using h1)
    · exact Or.inl (by simpa [Set.ext_iff] using h1)

/-! ### Qualités calculables -/

/-- Parmi les qualités d'un programme, on n'admet que celles qui ne dépendent que de ce qu'il
calcule, et qu'un calcul sait décider. Aucune ne partage les programmes. C'est le théorème de Rice
(1953), déjà présent dans Mathlib. -/
theorem calculables :
    IndivisiblePour (fun P : Nat.Partrec.Code → Prop => ComputablePred P ∧
      ∀ c d, Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval d → (P c ↔ P d)) := by
  rintro P ⟨h1, h2⟩
  rcases (ComputablePred.rice₂ {c | P c} (by simpa using h2)).mp (by simpa using h1) with h | h
  · exact Or.inr (by simpa [Set.ext_iff] using h)
  · exact Or.inl (by simpa [Set.ext_iff] using h)

/-! ### Qualités mesurables

Les individus sont ici les points d'un cercle, deux points comptant pour le même quand une rotation
d'une fraction de tour amène l'un sur l'autre. Connes donne ce genre d'exemple pour montrer des
espaces dont les points échappent à toute description par une suite de mesures. -/

/-- Le cercle de longueur 1. -/
abbrev Cercle := AddCircle (1 : ℝ)

/-- Deux points donnent le même individu s'ils diffèrent d'une fraction de tour. -/
def MemeIndividu (x y : Cercle) : Prop := ∃ q : ℚ, y = x + ((q : ℝ) : Cercle)

/-- Une qualité d'individus, vue sur les points : elle ne change pas quand on tourne d'une
fraction de tour. -/
def QualiteDIndividus (B : Set Cercle) : Prop :=
  ∀ (q : ℚ) (x : Cercle), x + ((q : ℝ) : Cercle) ∈ B ↔ x ∈ B

/-- Une qualité mesurable d'individus vaut de presque tous, ou de presque aucun. -/
theorem tout_ou_rien {B : Set Cercle} (hm : MeasurableSet B) (hq : QualiteDIndividus B) :
    (∀ᵐ x ∂(volume : Measure Cercle), x ∈ B) ∨ ∀ᵐ x ∂(volume : Measure Cercle), x ∉ B := by
  have hd : DenseRange (fun q : ℚ => ((q : ℝ) : Cercle)) :=
    DenseRange.comp (g := fun r : ℝ => (r : Cercle)) (f := fun q : ℚ => (q : ℝ))
      QuotientAddGroup.mk_surjective.denseRange Rat.denseRange_cast (AddCircle.continuous_mk' 1)
  refine eventuallyEmptyOrUniv_iff.mp ?_
  refine aeconst_of_dense_setOfPred_preimage_vadd_eq (M := Cercle) hm.nullMeasurableSet
    (Dense.mono ?_ hd)
  rintro _ ⟨q, rfl⟩
  refine Set.mem_ofPred.mpr ?_
  ext x
  rw [Set.mem_preimage, vadd_eq_add, add_comm]
  exact hq q x

/-- Une suite de qualités mesurables ne distingue pas les individus : presque tous ont exactement
les mêmes. -/
theorem presque_tous_semblables (B : ℕ → Set Cercle) (hm : ∀ n, MeasurableSet (B n))
    (hq : ∀ n, QualiteDIndividus (B n)) :
    ∃ c : ℕ → Prop, ∀ᵐ x ∂(volume : Measure Cercle), ∀ n, x ∈ B n ↔ c n := by
  refine ⟨fun n => ∀ᵐ z ∂(volume : Measure Cercle), z ∈ B n, ae_all_iff.mpr fun n => ?_⟩
  rcases tout_ou_rien (hm n) (hq n) with h | h
  · filter_upwards [h] with x hx
    exact ⟨fun _ => h, fun _ => hx⟩
  · filter_upwards [h] with x hx
    refine ⟨fun h1 => absurd h1 hx, fun h1 => ?_⟩
    obtain ⟨z, h2, h3⟩ := (h1.and h).exists
    exact absurd h2 h3

/-- Il reste donc deux individus différents que cette suite de qualités ne distingue pas. -/
theorem aucune_suite_ne_distingue (B : ℕ → Set Cercle) (hm : ∀ n, MeasurableSet (B n))
    (hq : ∀ n, QualiteDIndividus (B n)) :
    ∃ x y : Cercle, ¬ MemeIndividu x y ∧ ∀ n, x ∈ B n ↔ y ∈ B n := by
  obtain ⟨c, hc⟩ := presque_tous_semblables B hm hq
  have hz : ∀ z : Cercle, (volume : Measure Cercle) {z} = 0 := by
    intro z
    have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := z) 0
    rw [Metric.closedBall_zero] at h
    rw [h]
    simp
  have : NullSingletonClass (volume : Measure Cercle) := ⟨hz⟩
  obtain ⟨x, hx⟩ := hc.exists
  have h1 : ∀ᵐ y ∂(volume : Measure Cercle), ¬ MemeIndividu x y := by
    have h2 : (volume : Measure Cercle) (Set.range fun q : ℚ => x + ((q : ℝ) : Cercle)) = 0 :=
      (Set.countable_range _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with y hy
    rintro ⟨q, rfl⟩
    exact hy (Set.mem_range_self q)
  obtain ⟨y, hy, hxy⟩ := (hc.and h1).exists
  exact ⟨x, y, hxy, fun n => (hx n).trans (hy n).symm⟩

end Qualites
