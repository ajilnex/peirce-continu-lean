import Mathlib

/-!
  L'échelle des multitudes de Peirce est complète dans le monde de Zermelo. Enquête E006.
-/

open Cardinal

namespace Echelle

/-- L'hypothèse du continu généralisée, sur les barreaux finis de l'échelle : aucune
multitude strictement entre un barreau et le suivant. -/
def HCG : Prop :=
  ∀ (n : ℕ) (c : Cardinal.{0}), Cardinal.beth n ≤ c → c < Cardinal.beth ((n + 1 : ℕ)) →
    c = Cardinal.beth n

theorem echelle_complete (hcg : HCG) (c : Cardinal.{0}) (h0 : ℵ₀ ≤ c)
    (h1 : ∃ n : ℕ, c < Cardinal.beth n) : ∃ n : ℕ, c = Cardinal.beth n := by
  classical
  have hs := Nat.find_spec h1
  have hm := fun m => Nat.find_min h1 (m := m)
  rcases hn : Nat.find h1 with _ | n
  · rw [hn] at hs
    rw [Nat.cast_zero, Cardinal.beth_zero] at hs
    exact absurd h0 (not_le.mpr hs)
  · rw [hn] at hs
    refine ⟨n, hcg n c ?_ hs⟩
    exact not_lt.mp (hm n (by rw [hn]; exact Nat.lt_succ_self n))

/-- Dans V_{ω+ω}, qui satisfait les axiomes de Zermelo de 1908 mais pas l'axiome de
remplacement, et sous l'hypothèse du continu généralisée, toute multitude infinie est un
barreau de l'échelle de Peirce. -/
theorem echelle_complete_chez_Zermelo (hcg : HCG) (x : ZFSet.{0})
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0)) (h0 : ℵ₀ ≤ ZFSet.card x) :
    ∃ n : ℕ, ZFSet.card x = Cardinal.beth n := by
  apply echelle_complete hcg _ h0
  rw [ZFSet.mem_vonNeumann'] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a ≤ Ordinal.omega0 + n := by
    rcases le_total a Ordinal.omega0 with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨d, rfl⟩ : ∃ d, a = Ordinal.omega0 + d :=
        ⟨a - Ordinal.omega0, (Ordinal.add_sub_cancel_of_le h).symm⟩
      have hd : d < Ordinal.omega0 := by
        first
        | exact (add_lt_add_iff_left _).mp ha
        | exact (Ordinal.add_lt_add_iff_left _).mp ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
      exact ⟨n, le_rfl⟩
  refine ⟨n + 1, ?_⟩
  have h1 : ZFSet.card x ≤ Cardinal.beth n := by
    refine (ZFSet.card_mono (hxa.trans (ZFSet.vonNeumann_subset_of_le hn))).trans ?_
    rw [ZFSet.card_vonNeumann, Cardinal.beth_eq_preBeth]
  refine lt_of_le_of_lt h1 (Cardinal.beth_strictMono ?_)
  exact_mod_cast Nat.lt_succ_self n

/-- Et tous les barreaux y sont : V_{ω+n} est un ensemble de ce monde, de multitude ℶ_n. -/
theorem barreaux_presents (n : ℕ) :
    ZFSet.vonNeumann (Ordinal.omega0 + n) ∈
        ZFSet.vonNeumann.{0} (Ordinal.omega0 + Ordinal.omega0) ∧
      ZFSet.card (ZFSet.vonNeumann.{0} (Ordinal.omega0 + n)) = Cardinal.beth n := by
  constructor
  · rw [ZFSet.vonNeumann_mem_vonNeumann_iff]
    have hn : (n : Ordinal.{0}) < Ordinal.omega0 := by
      first
      | exact Ordinal.natCast_lt_omega0 n
      | exact Ordinal.lt_omega0.2 ⟨n, rfl⟩
      | simp
    first
    | exact (add_lt_add_iff_left _).mpr hn
    | exact (Ordinal.add_lt_add_iff_left _).mpr hn
  · rw [ZFSet.card_vonNeumann, Cardinal.beth_eq_preBeth]

end Echelle
