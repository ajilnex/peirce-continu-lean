import PeirceLean.Place.Insertion

/-!
  Le hachoir de Peirce (NEM 3:96). Enquête E011.
-/

namespace Place

/-- Les couteaux tombent aux points a i. Le morceau de x est formé des points qu'aucun
couteau ne sépare de x. -/
def Morceau {L : Type*} [LinearOrder L] {ι : Type*} (a : ι → L) (x : L) : Set L :=
  {y | ∀ i, (a i < x → a i < y) ∧ (x < a i → y < a i)}

/-- Si la ligne a toujours de la place, chaque morceau en a toujours aussi : chaque morceau
est une ligne, « just as completely a line as was the whole ». -/
theorem morceau_est_une_ligne {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) {ι : Type}
    (a : ι → L) (x : L) : PlaceEntre (Morceau a x) := by
  intro ι' κ' u v huv
  obtain ⟨z, h1, h2⟩ := hL (ι' ⊕ {i // a i < x}) (κ' ⊕ {i // x < a i})
    (Sum.elim (fun i => (u i).1) (fun i => a i.1)) (Sum.elim (fun j => (v j).1) (fun j => a j.1))
    (by
      rintro (i | ⟨i, hi⟩) (j | ⟨j, hj⟩)
      · exact huv i j
      · exact ((u i).2 j).2 hj
      · exact ((v j).2 i).1 hi
      · exact lt_trans hi hj)
  have hz : z ∈ Morceau a x := fun i =>
    ⟨fun hi => h1 (Sum.inr ⟨i, hi⟩), fun hi => h2 (Sum.inr ⟨i, hi⟩)⟩
  exact ⟨⟨z, hz⟩, fun i => h1 (Sum.inl i), fun j => h2 (Sum.inl j)⟩

/-- Donc aucun ensemble de couteaux, si nombreux soient-ils, ne réduit la ligne en points :
chaque morceau contient encore plus de points que toute multitude. -/
theorem aucun_morceau_reduit {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) {ι : Type}
    (a : ι → L) (x : L) : ¬ Small.{0} (Morceau a x) :=
  place_donc_supermultitude _ (morceau_est_une_ligne hL a x)

/-- Et il y a au moins autant de morceaux que de couteaux. -/
theorem autant_de_morceaux {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) {ι : Type}
    (a : ι → L) (ha : Function.Injective a) :
    ∃ g : ι → L, (∀ i j, a j ≠ g i) ∧ Function.Injective (fun i => Morceau a (g i)) := by
  have h : ∀ i, ∃ x, (∀ j, a j ≤ a i → a j < x) ∧ (∀ j, a i < a j → x < a j) := by
    intro i
    obtain ⟨x, h1, h2⟩ := hL {j // a j ≤ a i} {j // a i < a j} (fun j => a j.1) (fun j => a j.1)
      (fun j k => lt_of_le_of_lt j.2 k.2)
    exact ⟨x, fun j hj => h1 ⟨j, hj⟩, fun j hj => h2 ⟨j, hj⟩⟩
  choose g hg1 hg2 using h
  refine ⟨g, fun i j => ?_, fun i j hij => ?_⟩
  · rcases lt_or_ge (a i) (a j) with h | h
    · exact (hg2 i j h).ne'
    · exact (hg1 i j h).ne
  · by_contra hne
    have hij' : Morceau a (g i) = Morceau a (g j) := hij
    have hmem : g j ∈ Morceau a (g i) := by
      rw [hij']
      exact fun k => ⟨id, id⟩
    have hne' : a i ≠ a j := fun h => hne (ha h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact absurd ((hmem j).2 (hg2 i j h)) (not_lt.mpr (hg1 j j le_rfl).le)
    · exact absurd ((hmem i).1 (hg1 i i le_rfl)) (not_lt.mpr (hg2 j i h).le)

/-- La droite réelle, elle, est réduite en points par une multitude dénombrable de couteaux :
il suffit qu'il en tombe un à chaque fraction. -/
theorem droite_reelle_hachee (x : ℝ) : Morceau (fun q : ℚ => (q : ℝ)) x = {x} := by
  ext y
  constructor
  · intro hy
    rcases lt_trichotomy y x with h | h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((hy q).1 hq2) (not_lt.mpr hq1.le)
    · exact h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((hy q).2 hq1) (not_lt.mpr hq2.le)
  · intro hy
    have hy' : y = x := hy
    subst hy'
    exact fun q => ⟨id, id⟩

/-- Sur la droite réelle, il n'y a pas de place entre la suite 1, 1/2, 1/3, … et sa
limite 0. -/
theorem reels_sans_place : ¬ ∃ x : ℝ, 0 < x ∧ ∀ n : ℕ, x < 1 / ((n : ℝ) + 1) := by
  rintro ⟨x, h0, h⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  exact lt_irrefl _ (hn.trans (h n))

end Place
