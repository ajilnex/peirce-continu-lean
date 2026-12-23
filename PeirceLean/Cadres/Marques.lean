import Mathlib
import PeirceLean.Cadres.SansAxiome

/-!
  Des points exactement semblables, jusqu'à ce qu'on les marque. Enquête E016.

  Peirce, lettre à « Science », 16 mars 1900 (CP 3.568) : « Now the points on a line not yet
  actually determined are mere potentialities, and, as such, cannot react upon one another
  actually; and, per se, they are all exactly alike ». Et plus loin : « any possible multitude of
  points, once determined, become so distinct by the act of determination ».
  https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=the%20points%20on%20a%20line%20not%20yet%20actually%20determined%20are%20mere%20potentialities

  Ici la logique reste classique. On change autre chose : on n'admet pas n'importe quel groupe de
  points. Une transformation de la ligne est une correspondance de la ligne avec elle-même qui
  respecte l'ordre. Une qualité est admise, pour des marques données, si aucune transformation qui
  laisse les marques en place ne la change. Elle ne dépend donc que de l'ordre et des marques.

  La ligne est n'importe quel corps ordonné : des grandeurs qu'on peut comparer, additionner et
  diviser. Les nombres réels en sont un, et il y en a d'aussi grands qu'on veut.
-/

universe u

namespace Marques

section Ordre

variable {K : Type*} [LinearOrder K]

/-- La transformation g laisse en place toutes les marques. -/
def Fixe (F : Set K) (g : K ≃o K) : Prop := ∀ m ∈ F, g m = m

/-- Une qualité est admise, pour les marques F, si aucune transformation qui laisse les marques en
place ne la change. -/
def Admise (F : Set K) (P : K → Prop) : Prop :=
  ∀ g : K ≃o K, Fixe F g → ∀ x, P x ↔ P (g x)

/-- Deux points sont exactement semblables, pour les marques F, si aucune qualité admise ne les
distingue. -/
def Semblables (F : Set K) (x y : K) : Prop := SansAxiome.SemblablesPour (Admise F) x y

/-- Deux points sont exactement semblables si et seulement si une transformation, qui laisse les
marques en place, amène l'un sur l'autre. -/
theorem semblables_ssi_deplacement {F : Set K} {x y : K} :
    Semblables F x y ↔ ∃ g : K ≃o K, Fixe F g ∧ g x = y := by
  constructor
  · intro h
    have hP : Admise F (fun z => ∃ g : K ≃o K, Fixe F g ∧ g x = z) := by
      intro g hg z
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.trans g, fun m hm => by rw [OrderIso.trans_apply, hk m hm, hg m hm], rfl⟩
      · rintro ⟨k, hk, hkz⟩
        refine ⟨k.trans g.symm, fun m hm => ?_, ?_⟩
        · rw [OrderIso.trans_apply, hk m hm]
          exact g.injective (by rw [OrderIso.apply_symm_apply, hg m hm])
        · rw [OrderIso.trans_apply, hkz, OrderIso.symm_apply_apply]
    exact (h _ hP).mp ⟨OrderIso.refl K, fun _ _ => rfl, rfl⟩
  · rintro ⟨g, hg, rfl⟩ P hP
    exact hP g hg x

/-- Être avant une marque est une qualité admise. -/
theorem avant_admise {F : Set K} {m : K} (hm : m ∈ F) : Admise F (fun x => x < m) := by
  intro g hg x
  show x < m ↔ g x < m
  constructor
  · intro h
    have h1 := g.lt_iff_lt.mpr h
    rwa [hg m hm] at h1
  · intro h
    have h1 : g x < g m := by rw [hg m hm]; exact h
    exact g.lt_iff_lt.mp h1

/-- Être le point marqué m est une qualité admise. -/
theorem marque_admise {F : Set K} {m : K} (hm : m ∈ F) : Admise F (fun x => x = m) := by
  intro g hg x
  show x = m ↔ g x = m
  constructor
  · rintro rfl
    exact hg x hm
  · intro h
    exact g.injective (h.trans (hg m hm).symm)

/-- « once determined, become so distinct by the act of determination » (CP 3.568). Un point
marqué n'est exactement semblable à aucun autre. -/
theorem distinct_une_fois_marque {F : Set K} {m x : K} (hm : m ∈ F) (h : Semblables F m x) :
    x = m :=
  (h _ (marque_admise hm)).mp rfl

/-- Aucune correspondance admise avec un autre système ne distingue deux points exactement
semblables, que ce système soit fait de nombres ou d'autre chose. -/
theorem sans_correspondance {D : Type*} {F : Set K} {x y : K} (h : Semblables F x y)
    (f : K → D) (hf : ∀ g : K ≃o K, Fixe F g → ∀ z, f (g z) = f z) : f x = f y := by
  obtain ⟨g, hg, rfl⟩ := semblables_ssi_deplacement.mp h
  exact (hf g hg x).symm

end Ordre

section Corps

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Déplacer un point sans toucher au reste -/

/-- Étirer d'un facteur c tout ce qui suit p, sans rien changer avant p. -/
noncomputable def coude (p c : K) (hc : 0 < c) : K ≃o K :=
  StrictMono.orderIsoOfRightInverse (fun x => if x ≤ p then x else p + c * (x - p))
    (by
      intro x y hxy
      show (if x ≤ p then x else p + c * (x - p)) < if y ≤ p then y else p + c * (y - p)
      by_cases hx : x ≤ p
      · by_cases hy : y ≤ p
        · rw [ite_eq_left hx, ite_eq_left hy]
          exact hxy
        · rw [ite_eq_left hx, ite_eq_right hy]
          have h := mul_pos hc (sub_pos.mpr (not_le.mp hy))
          linarith
      · have hy : ¬ y ≤ p := fun h => hx (hxy.le.trans h)
        rw [ite_eq_right hx, ite_eq_right hy]
        have h := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy p) hc
        linarith)
    (fun y => if y ≤ p then y else p + c⁻¹ * (y - p))
    (by
      intro y
      show (if (if y ≤ p then y else p + c⁻¹ * (y - p)) ≤ p
          then (if y ≤ p then y else p + c⁻¹ * (y - p))
          else p + c * ((if y ≤ p then y else p + c⁻¹ * (y - p)) - p)) = y
      by_cases hy : y ≤ p
      · rw [ite_eq_left hy, ite_eq_left hy]
      · have h1 : ¬ p + c⁻¹ * (y - p) ≤ p := by
          have h := mul_pos (inv_pos.mpr hc) (sub_pos.mpr (not_le.mp hy))
          linarith
        rw [ite_eq_right hy, ite_eq_right h1, add_sub_cancel_left, mul_inv_cancel_left₀ hc.ne',
          add_sub_cancel])

theorem coude_avant {p c : K} (hc : 0 < c) {x : K} (hx : x ≤ p) : coude p c hc x = x := by
  show (if x ≤ p then x else p + c * (x - p)) = x
  rw [ite_eq_left hx]

theorem coude_apres {p c : K} (hc : 0 < c) {x : K} (hx : p < x) :
    coude p c hc x = p + c * (x - p) := by
  show (if x ≤ p then x else p + c * (x - p)) = p + c * (x - p)
  rw [ite_eq_right (not_le.mpr hx)]

/-- Entre l et r, on peut amener un point sur n'importe quel autre, sans rien changer hors de
l'intervalle. -/
theorem deplacer {l x y r : K} (hlx : l < x) (hxr : x < r) (hly : l < y) (hyr : y < r) :
    ∃ g : K ≃o K, g x = y ∧ ∀ t, t ≤ l ∨ r ≤ t → g t = t := by
  have h1 : 0 < x - l := sub_pos.mpr hlx
  have h2 : 0 < y - l := sub_pos.mpr hly
  have h3 : 0 < r - x := sub_pos.mpr hxr
  have h4 : 0 < r - y := sub_pos.mpr hyr
  obtain ⟨c, hc, hc'⟩ : ∃ c : K, 0 < c ∧ c * (x - l) = y - l :=
    ⟨(y - l) / (x - l), div_pos h2 h1, div_mul_cancel₀ _ h1.ne'⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k : K, 0 < k ∧ k * (r - x) = r - y :=
    ⟨(r - y) / (r - x), div_pos h4 h3, div_mul_cancel₀ _ h3.ne'⟩
  have hd : 0 < k * c⁻¹ := mul_pos hk (inv_pos.mpr hc)
  refine ⟨((coude l c hc).trans (coude y (k * c⁻¹) hd)).trans (coude r k⁻¹ (inv_pos.mpr hk)),
    ?_, ?_⟩
  · rw [OrderIso.trans_apply, OrderIso.trans_apply, coude_apres hc hlx, hc', add_sub_cancel,
      coude_avant hd le_rfl, coude_avant _ hyr.le]
  · intro t ht
    rw [OrderIso.trans_apply, OrderIso.trans_apply]
    rcases ht with ht | ht
    · rw [coude_avant hc ht, coude_avant hd (ht.trans hly.le),
        coude_avant _ (ht.trans (hly.trans hyr).le)]
    · have hlt : l < t := (hlx.trans hxr).trans_le ht
      have hpos : 0 < c * (t - x) := mul_pos hc (sub_pos.mpr (hxr.trans_le ht))
      have e1 : l + c * (t - l) = y + c * (t - x) := by linear_combination hc'
      have e2 : y + k * (t - x) = r + k * (t - r) := by linear_combination hk'
      have h5 : y < y + c * (t - x) := by linarith
      rw [coude_apres hc hlt, e1, coude_apres hd h5, add_sub_cancel_left, mul_assoc,
        inv_mul_cancel_left₀ hc.ne', e2]
      rcases ht.eq_or_lt with h | h
      · rw [← h, sub_self, mul_zero, add_zero]
        exact coude_avant _ le_rfl
      · have hpos2 : 0 < k * (t - r) := mul_pos hk (sub_pos.mpr h)
        have h6 : r < r + k * (t - r) := by linarith
        rw [coude_apres _ h6, add_sub_cancel_left, inv_mul_cancel_left₀ hk.ne', add_sub_cancel]

/-! ### Les points non marqués -/

/-- Dans un intervalle sans marque, deux points quelconques sont exactement semblables. -/
theorem semblables_sans_marque_entre {F : Set K} {l r x y : K} (hF : ∀ m ∈ F, m ≤ l ∨ r ≤ m)
    (hx : l < x ∧ x < r) (hy : l < y ∧ y < r) : Semblables F x y := by
  obtain ⟨g, h1, h2⟩ := deplacer hx.1 hx.2 hy.1 hy.2
  exact semblables_ssi_deplacement.mpr ⟨g, fun m hm => h2 m (hF m hm), h1⟩

/-- « per se, they are all exactly alike » (CP 3.568) : sans aucune marque, tous les points de la
ligne sont exactement semblables. -/
theorem tous_semblables (x y : K) : Semblables (∅ : Set K) x y :=
  semblables_ssi_deplacement.mpr
    ⟨OrderIso.addRight (y - x), fun m hm => absurd hm (Set.notMem_empty m), by simp⟩

/-- Sans aucune marque, on ne peut pas couper la ligne. -/
theorem sans_marque_indivisible : SansAxiome.IndivisiblePour (Admise (∅ : Set K)) :=
  (SansAxiome.indivisible_ssi_semblables (fun _ _ _ => Classical.em _) (0 : K)).mpr
    tous_semblables

/-- « Every point actually marked upon it breaks its continuity, in one sense » (CP 3.568) : dès
qu'un point est marqué, on peut couper la ligne en ce point. -/
theorem marquer_rompt (m : K) :
    Admise {m} (fun x => x < m) ∧ (∃ x, x < m) ∧ ∃ x, ¬ x < m :=
  ⟨avant_admise (Set.mem_singleton m), exists_lt m, m, lt_irrefl m⟩

theorem borne_gauche {F : Set K} (hF : F.Finite) (x : K) : ∃ l < x, ∀ m ∈ F, m < x → m ≤ l := by
  classical
  by_cases h : (hF.toFinset.filter (· < x)).Nonempty
  · refine ⟨(hF.toFinset.filter (· < x)).max' h, ?_, fun m hm hmx => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hm, hmx⟩)
  · refine ⟨x - 1, by linarith, fun m hm hmx => ?_⟩
    exact absurd ⟨m, Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hm, hmx⟩⟩ h

theorem borne_droite {F : Set K} (hF : F.Finite) (x : K) : ∃ r > x, ∀ m ∈ F, x < m → r ≤ m := by
  classical
  by_cases h : (hF.toFinset.filter (x < ·)).Nonempty
  · refine ⟨(hF.toFinset.filter (x < ·)).min' h, ?_, fun m hm hmx => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hm, hmx⟩)
  · refine ⟨x + 1, by linarith, fun m hm hmx => ?_⟩
    exact absurd ⟨m, Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hm, hmx⟩⟩ h

/-- On ne coupe qu'aux marques. S'il y a un nombre fini de marques, et aucune de x à y, aucune
qualité admise ne sépare x et y. -/
theorem coupe_aux_marques {F : Set K} (hF : F.Finite) {x y : K} (hxy : x ≤ y)
    (hlibre : ∀ m ∈ F, m < x ∨ y < m) : Semblables F x y := by
  obtain ⟨l, hl, hl'⟩ := borne_gauche hF x
  obtain ⟨r, hr, hr'⟩ := borne_droite hF y
  refine semblables_sans_marque_entre (l := l) (r := r) (fun m hm => ?_)
    ⟨hl, hxy.trans_lt hr⟩ ⟨hl.trans_le hxy, hr⟩
  rcases hlibre m hm with h | h
  · exact Or.inl (hl' m hm h)
  · exact Or.inr (hr' m hm h)

/-- « there are only so many points on the line as have been marked » (CP 3.568) : avec un nombre
fini de marques, les seuls points qu'une qualité admise désigne sont les points marqués. -/
theorem designe_ssi_marque {F : Set K} (hF : F.Finite) (x : K) :
    Admise F (fun z => z = x) ↔ x ∈ F := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨l, hl, hl'⟩ := borne_gauche hF x
    obtain ⟨r, hr, hr'⟩ := borne_droite hF x
    obtain ⟨y, hy, hy'⟩ := exists_between hr
    have hs : Semblables F x y := by
      refine semblables_sans_marque_entre (l := l) (r := r) (fun m hm => ?_) ⟨hl, hr⟩
        ⟨hl.trans hy, hy'⟩
      rcases lt_trichotomy m x with h1 | h1 | h1
      · exact Or.inl (hl' m hm h1)
      · exact absurd (h1 ▸ hm : x ∈ F) hx
      · exact Or.inr (hr' m hm h1)
    exact hy.ne' ((hs _ h).mp rfl)
  · exact marque_admise

/-! ### Le nombre des marques -/

/-- Si les points sont plus nombreux que les parties de la collection des marques, il reste deux
points différents et exactement semblables. -/
theorem trop_de_points {F : Set K} (h : 2 ^ Cardinal.mk F < Cardinal.mk K) :
    ∃ x y : K, x ≠ y ∧ Semblables F x y := by
  have hvide : ∃ l r : K, l < r ∧ ∀ m ∈ F, m ≤ l ∨ r ≤ m := by
    by_contra hno
    have hdense : ∀ l r : K, l < r → ∃ m ∈ F, l < m ∧ m < r := by
      intro l r hlr
      by_contra h1
      refine hno ⟨l, r, hlr, fun m hm => ?_⟩
      by_contra h2
      rw [not_or, not_le, not_le] at h2
      exact h1 ⟨m, hm, h2⟩
    have hinj : Function.Injective (fun x : K => {m : F | (m : K) < x}) := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨m, hm, h1, h2⟩ := hdense x y hlt
        have h3 := Set.ext_iff.mp hxy ⟨m, hm⟩
        simp only [Set.mem_ofPred_eq] at h3
        exact absurd (h3.mpr h2) (not_lt.mpr h1.le)
      · obtain ⟨m, hm, h1, h2⟩ := hdense y x hlt
        have h3 := Set.ext_iff.mp hxy ⟨m, hm⟩
        simp only [Set.mem_ofPred_eq] at h3
        exact absurd (h3.mp h2) (not_lt.mpr h1.le)
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set] at hle
    exact absurd h (not_lt.mpr hle)
  obtain ⟨l, r, hlr, hF⟩ := hvide
  obtain ⟨x, h1, h2⟩ := exists_between hlr
  obtain ⟨y, h3, h4⟩ := exists_between h2
  exact ⟨x, y, h3.ne, semblables_sans_marque_entre hF ⟨h1, h2⟩ ⟨h1.trans h3, h4⟩⟩

end Corps

/-- La ligne de l'analyse s'épuise : une fois marqués les points rationnels, qui ne forment qu'une
multitude dénombrable, deux points exactement semblables sont le même point. -/
theorem reels_epuises {x y : ℝ} (h : Semblables (Set.range ((↑) : ℚ → ℝ)) x y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((h _ (avant_admise (Set.mem_range_self q))).mp h1) (not_lt.mpr h2.le)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((h _ (avant_admise (Set.mem_range_self q))).mpr h1) (not_lt.mpr h2.le)

/-- Il y a des lignes aussi grandes qu'on veut. -/
theorem ligne_aussi_grande (S : Type u) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
      Cardinal.mk S ≤ Cardinal.mk K := by
  classical
  let U : Ultrafilter (Finset S) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset S)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  let rang : S → Finset S → ℝ := fun s i => if h : s ∈ i then ((i.equivFin ⟨s, h⟩ : ℕ) : ℝ) else 0
  refine ⟨Filter.Germ (U : Filter (Finset S)) ℝ, inferInstance, inferInstance, inferInstance,
    Cardinal.mk_le_of_injective
      (f := fun s => (Filter.Germ.ofFun (rang s) : Filter.Germ (U : Filter (Finset S)) ℝ)) ?_⟩
  intro s t hst
  have h1 : ∀ᶠ i in (U : Filter (Finset S)), rang s i = rang t i := Filter.Germ.coe_eq.mp hst
  have h2 : ∀ᶠ i in (U : Filter (Finset S)), {s, t} ≤ i :=
    (Filter.eventually_ge_atTop ({s, t} : Finset S)).filter_mono hU
  obtain ⟨i, h3, h4⟩ := (h1.and h2).exists
  have hs : s ∈ i := h4 (by simp)
  have ht : t ∈ i := h4 (by simp)
  simp only [rang, dite_eq_left hs, dite_eq_left ht] at h3
  have h5 := i.equivFin.injective (Fin.ext (Nat.cast_injective h3))
  exact congrArg Subtype.val h5

/-- « there is room for any multitude » (CP 3.568), dans ce cadre. Pour toute multitude, il y a une
ligne dont aucun marquage de cette multitude ne distingue tous les points. -/
theorem jamais_toutes_distinctes (κ : Cardinal.{u}) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
      ∀ F : Set K, Cardinal.mk F ≤ κ → ∃ x y : K, x ≠ y ∧ Semblables F x y := by
  obtain ⟨K, i1, i2, i3, hK⟩ := ligne_aussi_grande (Set (Set κ.out))
  refine ⟨K, i1, i2, i3, fun F hF => trop_de_points ?_⟩
  rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_out] at hK
  exact ((Cardinal.power_le_power_left two_ne_zero hF).trans_lt (Cardinal.cantor _)).trans_le hK

end Marques
