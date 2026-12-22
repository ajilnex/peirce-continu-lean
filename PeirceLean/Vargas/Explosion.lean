import PeirceLean.Vargas.Ordinal
import PeirceLean.Outils.Rang

/-!
  L'explosion d'un point : de la place à l'intérieur d'un lieu. Enquête E011.
-/

namespace VargasOrdinal

noncomputable section

section Ordre

variable {R : Type} [LinearOrder R] [Inhabited R]

/-- L'ordre de Vargas est irréflexif. -/
theorem lieu_lt_irrefl (x : Lieu R) : ¬ Lt x x := by
  rintro ⟨γ, -, -, -, h⟩
  exact lt_irrefl _ h

/-- L'ordre de Vargas est transitif, aux longueurs ordinales quelconques. -/
theorem lieu_lt_trans {x y z : Lieu R} (h1 : Lt x y) (h2 : Lt y z) : Lt x z := by
  obtain ⟨γ, hx, hy, hag, hlt⟩ := h1
  obtain ⟨δ, hy', hz, hag', hlt'⟩ := h2
  rcases lt_trichotomy γ δ with h | h | h
  · refine ⟨γ, hx, h.trans hz, fun ε hε => (hag ε hε).trans (hag' ε (hε.trans h)), ?_⟩
    rw [← hag' γ h]
    exact hlt
  · subst h
    exact ⟨γ, hx, hz, fun ε hε => (hag ε hε).trans (hag' ε hε), hlt.trans hlt'⟩
  · refine ⟨δ, h.trans hx, hz, fun ε hε => (hag ε (hε.trans h)).trans (hag' ε hε), ?_⟩
    rw [hag δ h]
    exact hlt'

/-- Ce qui est avant x est avant tout ce qui est dans x. -/
theorem lt_concat_droite {w x : Lieu R} (z : Lieu R) (h : Lt w x) : Lt w (concat x z) := by
  obtain ⟨γ, hw, hx, hag, hlt⟩ := h
  refine ⟨γ, hw, lt_of_lt_of_le hx (le_add_droite _ _), fun δ hδ => ?_, ?_⟩
  · rw [concat_val_lt (hδ.trans hx)]
    exact hag δ hδ
  · rw [concat_val_lt hx]
    exact hlt

/-- Ce qui est après x est après tout ce qui est dans x. -/
theorem lt_concat_gauche {w x : Lieu R} (z : Lieu R) (h : Lt x w) : Lt (concat x z) w := by
  obtain ⟨γ, hx, hw, hag, hlt⟩ := h
  refine ⟨γ, lt_of_lt_of_le hx (le_add_droite _ _), hw, fun δ hδ => ?_, ?_⟩
  · rw [concat_val_lt (hδ.trans hx)]
    exact hag δ hδ
  · rw [concat_val_lt hx]
    exact hlt

end Ordre

section Eclats

variable {R : Type} [LinearOrder R] [Inhabited R] {P : Type} [LinearOrder P]

open Classical in
/-- Le lieu qui code p : à chaque rang, b si l'individu de ce rang est ≤ p, et a sinon. -/
def eclat (rang : P → Ordinal.{0}) (κ : Ordinal.{0}) (hκ : ∀ p, rang p < κ) (a b : R) (p : P) :
    Lieu R where
  len := κ
  val γ := if γ < κ then (if ∃ q, rang q = γ ∧ q ≤ p then b else a) else default
  len_pos := lt_of_le_of_lt (by first | exact zero_le _ | exact Ordinal.zero_le _) (hκ p)
  val_eq γ h := by simp [not_lt.mpr h]

open Classical in
theorem eclat_val (rang : P → Ordinal.{0}) (κ : Ordinal.{0}) (hκ : ∀ p, rang p < κ) (a b : R)
    (p : P) {γ : Ordinal.{0}} (hγ : γ < κ) :
    (eclat rang κ hκ a b p).val γ = if ∃ q, rang q = γ ∧ q ≤ p then b else a := by
  show (if γ < κ then (if ∃ q, rang q = γ ∧ q ≤ p then b else a) else default) = _
  simp only [hγ, if_true]

theorem eclat_lt {rang : P → Ordinal.{0}} (hinj : Function.Injective rang) {κ : Ordinal.{0}}
    (hκ : ∀ p, rang p < κ) {a b : R} (hab : a < b) {p q : P} (hpq : p < q) :
    Lt (eclat rang κ hκ a b p) (eclat rang κ hκ a b q) := by
  classical
  let S : Set Ordinal.{0} :=
    {γ | γ < κ ∧ (eclat rang κ hκ a b p).val γ ≠ (eclat rang κ hκ a b q).val γ}
  have hS : S.Nonempty := by
    refine ⟨rang q, hκ q, ?_⟩
    rw [eclat_val rang κ hκ a b p (hκ q), eclat_val rang κ hκ a b q (hκ q)]
    have h1 : ¬ ∃ r, rang r = rang q ∧ r ≤ p := by
      rintro ⟨r, hr, hrp⟩
      rw [hinj hr] at hrp
      exact absurd hpq (not_lt.mpr hrp)
    have h2 : ∃ r, rang r = rang q ∧ r ≤ q := ⟨q, rfl, le_rfl⟩
    simp only [h1, h2, if_true, if_false]
    exact ne_of_lt hab
  obtain ⟨γ, ⟨hγκ, hγ⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{0})) S hS
  refine ⟨γ, hγκ, hγκ, fun δ hδ => ?_, ?_⟩
  · by_contra hne
    exact hmin δ ⟨hδ.trans hγκ, hne⟩ hδ
  · rw [eclat_val rang κ hκ a b p hγκ, eclat_val rang κ hκ a b q hγκ] at hγ ⊢
    by_cases h1 : ∃ r, rang r = γ ∧ r ≤ p
    · have h2 : ∃ r, rang r = γ ∧ r ≤ q := by
        obtain ⟨r, hr, hrp⟩ := h1
        exact ⟨r, hr, hrp.trans hpq.le⟩
      simp only [h1, h2, if_true] at hγ
      exact absurd rfl hγ
    · by_cases h2 : ∃ r, rang r = γ ∧ r ≤ q
      · simp only [h1, h2, if_true, if_false]
        exact hab
      · simp only [h1, h2, if_false] at hγ
        exact absurd rfl hγ

/-- L'explosion d'un point (RLT 160). Un lieu x peut éclater en autant de lieux qu'on veut,
rangés dans l'ordre linéaire qu'on veut. Tous ces lieux sont dans x, et ils gardent la place
de x : ce qui était avant x est avant eux, ce qui était après x est après eux. -/
theorem explosion (P : Type) [LinearOrder P] {a b : R} (hab : a < b) (x : Lieu R) :
    ∃ f : P → Lieu R, (∀ p, Dans (f p) x) ∧ (∀ p q, p < q ↔ Lt (f p) (f q)) ∧
      (∀ w p, Lt w x → Lt w (f p)) ∧ (∀ w p, Lt x w → Lt (f p) w) := by
  obtain ⟨rang, κ, hinj, hκ⟩ := existe_rang P
  have hmono : ∀ p q : P, p < q →
      Lt (concat x (eclat rang κ hκ a b p)) (concat x (eclat rang κ hκ a b q)) :=
    fun p q h => (lt_concat_iff x _ _).mpr (eclat_lt hinj hκ hab h)
  refine ⟨fun p => concat x (eclat rang κ hκ a b p), fun p => concat_dans x _,
    fun p q => ⟨hmono p q, fun h => ?_⟩, fun w p h => lt_concat_droite _ h,
    fun w p h => lt_concat_gauche _ h⟩
  rcases lt_trichotomy p q with h' | h' | h'
  · exact h'
  · subst h'
    exact absurd h (lieu_lt_irrefl _)
  · exact absurd (lieu_lt_trans h (hmono q p h')) (lieu_lt_irrefl _)

/-- Le cas que Peirce mentionne : les irrationnels compris entre 0 et 1. -/
theorem explosion_irrationnels (x : Lieu ℝ) :
    ∃ f : {r : ℝ // Irrational r ∧ 0 < r ∧ r < 1} → Lieu ℝ, (∀ p, Dans (f p) x) ∧
      (∀ p q, p < q ↔ Lt (f p) (f q)) := by
  obtain ⟨f, h1, h2, -, -⟩ :=
    explosion {r : ℝ // Irrational r ∧ 0 < r ∧ r < 1} (zero_lt_one (α := ℝ)) x
  exact ⟨f, h1, h2⟩

end Eclats

/-! ### Mais pas de place entre deux groupes de lieux -/

/-- Le lieu de longueur 1 dont l'unique terme est r. -/
def seul (r : ℝ) : Lieu ℝ where
  len := 1
  val γ := if γ = 0 then r else default
  len_pos := zero_lt_one
  val_eq γ h := by
    have h0 : γ ≠ 0 := by
      intro h0
      rw [h0] at h
      exact absurd h (not_le.mpr zero_lt_one)
    simp [h0]

theorem seul_val (r : ℝ) : (seul r).val 0 = r := by
  show (if (0 : Ordinal.{0}) = 0 then r else default) = r
  simp

theorem lt_un {γ : Ordinal.{0}} (h : γ < 1) : γ = 0 := by
  first
  | exact Ordinal.lt_one_iff_zero.mp h
  | exact Order.lt_one_iff.mp h
  | simpa using h

/-- Entre le lieu 0 et les lieux 1, 1/2, 1/3, …, il n'y a aucun lieu : l'ordre de Vargas ne
laisse pas toujours de place *entre* des lieux déjà marqués. -/
theorem pas_de_place_entre :
    (∀ n : ℕ, Lt (seul 0) (seul (1 / ((n : ℝ) + 1)))) ∧
      ¬ ∃ z : Lieu ℝ, Lt (seul 0) z ∧ ∀ n : ℕ, Lt z (seul (1 / ((n : ℝ) + 1))) := by
  constructor
  · intro n
    refine ⟨0, zero_lt_one, zero_lt_one, fun δ hδ => ?_, ?_⟩
    · exact absurd hδ (not_lt.mpr (by first | exact zero_le _ | exact Ordinal.zero_le _))
    · rw [seul_val, seul_val]
      positivity
  · rintro ⟨z, ⟨γ, hγ, -, -, h1⟩, h2⟩
    have hγ0 : γ = 0 := lt_un hγ
    subst hγ0
    rw [seul_val] at h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
    obtain ⟨δ, -, hδ, -, h3⟩ := h2 n
    have hδ0 : δ = 0 := lt_un hδ
    subst hδ0
    rw [seul_val] at h3
    exact lt_irrefl _ (hn.trans h3)

end

end VargasOrdinal
