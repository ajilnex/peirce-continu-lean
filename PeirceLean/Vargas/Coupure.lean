import PeirceLean.Vargas.Explosion
import PeirceLean.Place.Dilemme

/-!
  Peut-on couper la ligne de Vargas sans entamer aucun lieu ? Enquêtes E007 et E012.

  Vargas part de ℝ et non de ℚ, parce que la ligne construite sur ℚ se sépare comme ℚ
  (Shapiro et Hellman 2021, p. 339). Le fichier vérifie cette remarque, puis en montre la
  limite : dès que les lieux ont tous la même longueur, supérieure à 1, la ligne construite
  sur ℝ se coupe librement elle aussi.
-/

namespace VargasOrdinal

noncomputable section

section Partage

variable {R : Type} [LinearOrder R] [Inhabited R]

theorem seul_lt {r : R} {x : Lieu R} : Lt (seul r) x ↔ r < x.val 0 := by
  constructor
  · rintro ⟨γ, hγ, -, -, h⟩
    have h0 : γ = 0 := lt_un hγ
    subst h0
    rwa [seul_val] at h
  · intro h
    refine ⟨0, zero_lt_one, x.len_pos, fun δ hδ => absurd hδ (not_lt.mpr zero_le), ?_⟩
    rwa [seul_val]

theorem lt_seul {r : R} {x : Lieu R} : Lt x (seul r) ↔ x.val 0 < r := by
  constructor
  · rintro ⟨γ, -, hγ, -, h⟩
    have h0 : γ = 0 := lt_un hγ
    subst h0
    rwa [seul_val] at h
  · intro h
    refine ⟨0, x.len_pos, zero_lt_one, fun δ hδ => absurd hδ (not_lt.mpr zero_le), ?_⟩
    rwa [seul_val]

theorem lt_de_premier_terme {x y : Lieu R} (h : x.val 0 < y.val 0) : Lt x y :=
  ⟨0, x.len_pos, y.len_pos, fun _ hδ => absurd hδ (not_lt.mpr zero_le), h⟩

/-- Séparer la ligne de Vargas en deux groupes de lieux, le premier tout entier avant le
second, sans dernier lieu à gauche ni premier lieu à droite. -/
structure PartageLibre (A : Set (Lieu R)) : Prop where
  gauche : A.Nonempty
  droite : Aᶜ.Nonempty
  avant : ∀ a ∈ A, ∀ b ∈ Aᶜ, Lt a b
  sans_dernier : ∀ a ∈ A, ∃ a' ∈ A, Lt a a'
  sans_premier : ∀ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, Lt b' b

/-- Un partage n'entame aucun lieu : ce qui est dans un lieu reste du même côté que lui. -/
theorem partage_garde_les_lieux {A : Set (Lieu R)} (h : ∀ a ∈ A, ∀ b ∈ Aᶜ, Lt a b)
    {x y : Lieu R} (hyx : Dans y x) : x ∈ A ↔ y ∈ A := by
  constructor
  · intro hx
    by_contra hy
    obtain ⟨γ, hγ, -, -, hlt⟩ := h x hx y hy
    rw [hyx.2 γ hγ] at hlt
    exact lt_irrefl _ hlt
  · intro hy
    by_contra hx
    obtain ⟨γ, -, hγ, -, hlt⟩ := h y hy x hx
    rw [hyx.2 γ hγ] at hlt
    exact lt_irrefl _ hlt

theorem partage_premier_terme {A : Set (Lieu R)} (h : ∀ a ∈ A, ∀ b ∈ Aᶜ, Lt a b)
    (x : Lieu R) : x ∈ A ↔ seul (x.val 0) ∈ A := by
  constructor
  · intro hx
    by_contra hy
    exact lt_irrefl _ (lt_seul.mp (h x hx _ hy))
  · intro hy
    by_contra hx
    exact lt_irrefl _ (seul_lt.mp (h _ hy x hx))

/-- La ligne de Vargas a un partage libre si et seulement si la ligne R dont on part se coupe
librement : imbriquer des copies de R sans fin n'y change rien. -/
theorem partage_libre_iff :
    (∃ A : Set (Lieu R), PartageLibre A) ↔ ∃ S : Set R, Place.CoupureLibre R S := by
  constructor
  · rintro ⟨A, h⟩
    have hp := partage_premier_terme h.avant
    refine ⟨{r | seul r ∈ A}, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := h.gauche
      exact ⟨a.val 0, (hp a).mp ha⟩
    · obtain ⟨b, hb⟩ := h.droite
      exact ⟨b.val 0, fun hb' => hb ((hp b).mpr hb')⟩
    · intro r hr s hs
      have hr' : seul r ∈ A := hr
      have hs' : seul s ∈ Aᶜ := hs
      have h1 := lt_seul.mp (h.avant _ hr' _ hs')
      rwa [seul_val] at h1
    · intro r hr
      have hr' : seul r ∈ A := hr
      obtain ⟨a, ha, hlt⟩ := h.sans_dernier _ hr'
      exact ⟨a.val 0, (hp a).mp ha, seul_lt.mp hlt⟩
    · intro s hs
      have hs' : seul s ∈ Aᶜ := hs
      obtain ⟨b, hb, hlt⟩ := h.sans_premier _ hs'
      exact ⟨b.val 0, fun hb' => hb ((hp b).mpr hb'), lt_seul.mp hlt⟩
  · rintro ⟨S, h⟩
    refine ⟨{x | x.val 0 ∈ S}, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := h.gauche
      refine ⟨seul r, ?_⟩
      show (seul r).val 0 ∈ S
      rw [seul_val]
      exact hr
    · obtain ⟨s, hs⟩ := h.droite
      refine ⟨seul s, ?_⟩
      show (seul s).val 0 ∈ Sᶜ
      rw [seul_val]
      exact hs
    · intro a ha b hb
      have ha' : a.val 0 ∈ S := ha
      have hb' : b.val 0 ∈ Sᶜ := hb
      exact lt_de_premier_terme (h.avant _ ha' _ hb')
    · intro a ha
      have ha' : a.val 0 ∈ S := ha
      obtain ⟨r, hr, hlt⟩ := h.sans_dernier _ ha'
      refine ⟨seul r, ?_, lt_seul.mpr hlt⟩
      show (seul r).val 0 ∈ S
      rw [seul_val]
      exact hr
    · intro b hb
      have hb' : b.val 0 ∈ Sᶜ := hb
      obtain ⟨s, hs, hlt⟩ := h.sans_premier _ hb'
      refine ⟨seul s, ?_, seul_lt.mpr hlt⟩
      show (seul s).val 0 ∈ Sᶜ
      rw [seul_val]
      exact hs

end Partage

/-! ### Sur ℝ et sur ℚ -/

/-- Sur ℝ, deux groupes de lieux qui se suivent ont toujours, au contact, un dernier lieu ou un
premier lieu. -/
theorem lieux_reels_sans_partage_libre (A : Set (Lieu ℝ)) : ¬ PartageLibre A := fun h => by
  obtain ⟨S, hS⟩ := partage_libre_iff.mp ⟨A, h⟩
  exact Place.reels_sans_coupure_libre S hS

/-- La coupure de ℚ à la racine de deux. -/
theorem rationnels_coupure_libre : Place.CoupureLibre ℚ {q : ℚ | (q : ℝ) < √2} := by
  refine ⟨⟨0, ?_⟩, ⟨2, ?_⟩, ?_, ?_, ?_⟩
  · show ((0 : ℚ) : ℝ) < √2
    rw [Rat.cast_zero]
    exact Real.sqrt_pos.mpr two_pos
  · show ¬ ((2 : ℚ) : ℝ) < √2
    rw [not_lt]
    refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩ <;> norm_num
  · intro a ha b hb
    have h1 : (a : ℝ) < √2 := ha
    have h2 : √2 ≤ (b : ℝ) := not_lt.mp hb
    exact Rat.cast_lt.mp (h1.trans_le h2)
  · intro a ha
    have h1 : (a : ℝ) < √2 := ha
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    exact ⟨q, hq2, Rat.cast_lt.mp hq1⟩
  · intro b hb
    have h2 : √2 ≤ (b : ℝ) := not_lt.mp hb
    have h3 : √2 < (b : ℝ) := lt_of_le_of_ne h2 fun h => irrational_sqrt_two ⟨b, h.symm⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
    exact ⟨q, not_lt.mpr hq1.le, Rat.cast_lt.mp hq2⟩

/-- Sur ℚ, au contraire, un tel partage existe : la remarque de Vargas est exacte. -/
theorem lieux_rationnels_se_partagent : ∃ A : Set (Lieu ℚ), PartageLibre A :=
  partage_libre_iff.mpr ⟨_, rationnels_coupure_libre⟩

/-! ### À longueur fixée, la ligne se coupe librement même sur ℝ -/

/-- Le lieu x, dont le deuxième terme est déplacé de t. -/
def deplacer (x : Lieu ℝ) (h : 1 < x.len) (t : ℝ) : Lieu ℝ where
  len := x.len
  val γ := if γ = 1 then x.val 1 + t else x.val γ
  len_pos := x.len_pos
  val_eq γ hγ := by
    have h1 : γ ≠ 1 := by
      intro h1
      rw [h1] at hγ
      exact absurd h (not_lt.mpr hγ)
    simp only [h1, ite_false]
    exact x.val_eq γ hγ

theorem deplacer_zero (x : Lieu ℝ) (h : 1 < x.len) (t : ℝ) :
    (deplacer x h t).val 0 = x.val 0 := by
  have h01 : (0 : Ordinal.{0}) ≠ 1 := ne_of_lt zero_lt_one
  show (if (0 : Ordinal.{0}) = 1 then x.val 1 + t else x.val 0) = x.val 0
  simp only [h01, ite_false]

theorem deplacer_un (x : Lieu ℝ) (h : 1 < x.len) (t : ℝ) :
    (deplacer x h t).val 1 = x.val 1 + t := by
  show (if (1 : Ordinal.{0}) = 1 then x.val 1 + t else x.val 1) = x.val 1 + t
  simp

theorem lt_deplacer (x : Lieu ℝ) (h : 1 < x.len) {t : ℝ} (ht : 0 < t) :
    Lt x (deplacer x h t) := by
  refine ⟨1, h, h, fun δ hδ => ?_, ?_⟩
  · have h0 : δ = 0 := lt_un hδ
    subst h0
    exact (deplacer_zero x h t).symm
  · rw [deplacer_un]
    linarith

theorem deplacer_lt (x : Lieu ℝ) (h : 1 < x.len) {t : ℝ} (ht : t < 0) :
    Lt (deplacer x h t) x := by
  refine ⟨1, h, h, fun δ hδ => ?_, ?_⟩
  · have h0 : δ = 0 := lt_un hδ
    subst h0
    exact deplacer_zero x h t
  · rw [deplacer_un]
    linarith

/-- Le lieu de longueur α dont tous les termes valent r. -/
def plat (α : Ordinal.{0}) (h : 0 < α) (r : ℝ) : Lieu ℝ where
  len := α
  val γ := if γ < α then r else default
  len_pos := h
  val_eq γ hγ := by simp [not_lt.mpr hγ]

theorem plat_zero (α : Ordinal.{0}) (h : 0 < α) (r : ℝ) : (plat α h r).val 0 = r := by
  show (if (0 : Ordinal.{0}) < α then r else default) = r
  simp only [h, ite_true]

/-- Les lieux d'une même longueur α forment une ligne en ordre linéaire. Dès que α dépasse 1,
cette ligne se coupe librement, même construite sur ℝ, et cela en tout réel r : d'un côté ce
qui est dans les lieux jusqu'à r, de l'autre ce qui est dans les lieux après r. -/
theorem longueur_fixe_se_coupe {α : Ordinal.{0}} (hα : 1 < α) (r : ℝ) :
    ∃ A : Set {x : Lieu ℝ // x.len = α}, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ Aᶜ, Lt a.1 b.1) ∧ (∀ a ∈ A, ∃ a' ∈ A, Lt a.1 a'.1) ∧
      ∀ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, Lt b'.1 b.1 := by
  have h0 : 0 < α := zero_lt_one.trans hα
  refine ⟨{x | x.1.val 0 ≤ r}, ⟨⟨plat α h0 r, rfl⟩, ?_⟩, ⟨⟨plat α h0 (r + 1), rfl⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · show (plat α h0 r).val 0 ≤ r
    exact (plat_zero α h0 r).le
  · show ¬ (plat α h0 (r + 1)).val 0 ≤ r
    rw [plat_zero, not_le]
    linarith
  · intro a ha b hb
    have h1 : a.1.val 0 ≤ r := ha
    have h2 : r < b.1.val 0 := not_le.mp hb
    exact lt_de_premier_terme (h1.trans_lt h2)
  · intro a ha
    have h1 : 1 < a.1.len := lt_of_lt_of_eq hα a.2.symm
    have h2 : a.1.val 0 ≤ r := ha
    refine ⟨⟨deplacer a.1 h1 1, a.2⟩, ?_, lt_deplacer a.1 h1 one_pos⟩
    show (deplacer a.1 h1 1).val 0 ≤ r
    rw [deplacer_zero]
    exact h2
  · intro b hb
    have h1 : 1 < b.1.len := lt_of_lt_of_eq hα b.2.symm
    have h2 : ¬ b.1.val 0 ≤ r := hb
    refine ⟨⟨deplacer b.1 h1 (-1), b.2⟩, ?_, deplacer_lt b.1 h1 (by norm_num)⟩
    show ¬ (deplacer b.1 h1 (-1)).val 0 ≤ r
    rw [deplacer_zero]
    exact h2

end

end VargasOrdinal
