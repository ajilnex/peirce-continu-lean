import PeirceLean.Connexion.AutantDeParties
import PeirceLean.Connexion.SingularitesTopiques
import PeirceLean.Connexion.Relations

/-!
  Une ligne qui revient sur elle-même. Enquête E010.

  Peirce tient qu'aucun continu parfait ne peut se définir par une relation entre deux points,
  et qu'une relation entre trois points donne au contraire « a self-returning line […] with no
  discontinuity whatever » (RLT 250).

  Un point de l'anneau est une position sur un cercle, qui varie continûment selon l'occasion.
  L'identité et l'ordre circulaire des points sont gradués : ils valent les occasions autour
  desquelles ils ont lieu.
-/

open TopologicalSpace

namespace Anneau

noncomputable section

/-- Les positions : un cercle de longueur 1. -/
abbrev Cercle : Type := AddCircle (1 : ℝ)

/-- Les points de l'anneau : des positions qui varient continûment selon l'occasion. -/
abbrev Point : Type := C(ℝ, Cercle)

/-- L'identité des points est graduée par les occasions autour desquelles ils coïncident. -/
def identite : Fusion.Identite (Opens ℝ) Point where
  eg f g := ⟨interior {t | f t = g t}, isOpen_interior⟩
  refl f := by
    apply Opens.ext
    rw [Opens.coe_top]
    show interior {t : ℝ | f t = f t} = Set.univ
    have h : {t : ℝ | f t = f t} = Set.univ := Set.eq_univ_of_forall fun t => rfl
    rw [h, interior_univ]
  symm f g := by
    apply Opens.ext
    show interior {t : ℝ | f t = g t} = interior {t : ℝ | g t = f t}
    have h : {t : ℝ | f t = g t} = {t : ℝ | g t = f t} := by
      ext t
      exact eq_comm
    rw [h]
  trans f g h := by
    intro t ht
    have h1 : t ∈ interior {t : ℝ | f t = g t} := (Opens.mem_inf.mp ht).1
    have h2 : t ∈ interior {t : ℝ | g t = h t} := (Opens.mem_inf.mp ht).2
    show t ∈ interior {t : ℝ | f t = h t}
    rw [mem_interior_iff_mem_nhds] at h1 h2 ⊢
    filter_upwards [h1, h2] with s hs1 hs2
    exact Eq.trans hs1 hs2

/-- La relation triadique : « en partant de a dans un sens donné, on atteint b avant c »,
graduée par les occasions autour desquelles elle a lieu. -/
def entre (a b c : Point) : Opens ℝ :=
  ⟨interior {t | SBtw.sbtw (a t) (b t) (c t)}, isOpen_interior⟩

/-! ### Pas de coupure, pas d'exception -/

/-- Deux points quelconques sont reliés par un troisième, qui se confond avec le premier à
certaines occasions et avec le second à d'autres. -/
theorem relier (f g : Point) :
    ∃ h : Point, identite.eg f h ≠ ⊥ ∧ identite.eg h g ≠ ⊥ := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (g 1)
  have hγ : Continuous fun t : ℝ => ((a + t * (b - a) : ℝ) : Cercle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have h1 : Continuous fun t : ℝ =>
      if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t := by
    refine Continuous.if_le hγ g.continuous continuous_id' continuous_const fun t ht => ?_
    have ht' : t = 1 := ht
    have e : a + 1 * (b - a) = b := by ring
    show ((a + t * (b - a) : ℝ) : Cercle) = g t
    rw [ht', e]
    exact hb
  have h2 : Continuous fun t : ℝ =>
      if t ≤ 0 then f t else if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t := by
    refine Continuous.if_le f.continuous h1 continuous_id' continuous_const fun t ht => ?_
    have ht' : t = 0 := ht
    have e : a + 0 * (b - a) = a := by ring
    show f t = if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t
    rw [ht', ite_eq_left zero_le_one, e]
    exact ha.symm
  refine ⟨⟨_, h2⟩, ?_, ?_⟩
  · refine PlaceEtCohesion.pas_vide (t := -1) ?_
    show (-1 : ℝ) ∈ interior {t : ℝ | f t = if t ≤ 0 then f t else
      if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t}
    refine mem_interior.mpr ⟨Set.Iio 0, fun t ht => ?_, isOpen_Iio, ?_⟩
    · have ht' : t < 0 := ht
      show f t = if t ≤ 0 then f t else
        if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t
      rw [ite_eq_left ht'.le]
    · show (-1 : ℝ) < 0
      norm_num
  · refine PlaceEtCohesion.pas_vide (t := 2) ?_
    show (2 : ℝ) ∈ interior {t : ℝ | (if t ≤ 0 then f t else
      if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t) = g t}
    refine mem_interior.mpr ⟨Set.Ioi 1, fun t ht => ?_, isOpen_Ioi, ?_⟩
    · have ht' : 1 < t := ht
      show (if t ≤ 0 then f t else
        if t ≤ 1 then ((a + t * (b - a) : ℝ) : Cercle) else g t) = g t
      rw [ite_eq_right (not_le.mpr (zero_lt_one.trans ht')), ite_eq_right (not_le.mpr ht')]
    · show (1 : ℝ) < 2
      norm_num

/-- L'anneau ne se coupe pas. -/
theorem indivisible : Cohesion.Indivisible identite :=
  Cohesion.indivisible_si_relies identite (fun _ _ => PlaceEtCohesion.occasions_connexes) relier

theorem sbtw_tourner (a b c s : Cercle) :
    SBtw.sbtw (a + s) (b + s) (c + s) ↔ SBtw.sbtw a b c := by
  rw [sbtw_iff_not_btw, sbtw_iff_not_btw, Relations.btw_tourner]

/-- Règle (2) sur l'anneau : tous les points se valent, extrémités comprises, puisqu'il n'y en a
pas. N'importe quel point prend la place de n'importe quel autre quand l'anneau tourne, et les
degrés de l'identité et de la relation triadique ne changent pas. -/
theorem homogene (x y : Point) :
    ∃ φ : Point ≃ Point, φ x = y ∧
      (∀ a b, identite.eg (φ a) (φ b) = identite.eg a b) ∧
      ∀ a b c, entre (φ a) (φ b) (φ c) = entre a b c := by
  refine ⟨Equiv.addRight (y - x), ?_, fun a b => ?_, fun a b c => ?_⟩
  · show x + (y - x) = y
    abel
  · apply Opens.ext
    show interior {t : ℝ | a t + (y - x) t = b t + (y - x) t} = interior {t : ℝ | a t = b t}
    have h : {t : ℝ | a t + (y - x) t = b t + (y - x) t} = {t : ℝ | a t = b t} := by
      ext t
      exact add_left_inj _
    rw [h]
  · apply Opens.ext
    show interior {t : ℝ | SBtw.sbtw (a t + (y - x) t) (b t + (y - x) t) (c t + (y - x) t)} =
      interior {t : ℝ | SBtw.sbtw (a t) (b t) (c t)}
    have h : {t : ℝ | SBtw.sbtw (a t + (y - x) t) (b t + (y - x) t) (c t + (y - x) t)} =
        {t : ℝ | SBtw.sbtw (a t) (b t) (c t)} := by
      ext t
      exact sbtw_tourner (a t) (b t) (c t) ((y - x) t)
    rw [h]

/-! ### Pas de relation entre deux points -/

/-- Le point opposé à 0. -/
def oppose : Point := ContinuousMap.const ℝ ((1 / 2 : ℝ) : Cercle)

theorem demi_tour : oppose + oppose = 0 := by
  apply ContinuousMap.ext
  intro t
  show ((1 / 2 : ℝ) : Cercle) + ((1 / 2 : ℝ) : Cercle) = 0
  rw [← AddCircle.coe_add, add_halves]
  exact AddCircle.coe_period 1

theorem oppose_distinct : identite.eg 0 oppose = ⊥ := by
  apply Opens.ext
  rw [Opens.coe_bot]
  show interior {t : ℝ | (0 : Cercle) = ((1 / 2 : ℝ) : Cercle)} = ∅
  have h : {t : ℝ | (0 : Cercle) = ((1 / 2 : ℝ) : Cercle)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ht => ?_
    have h1 : (0 : Cercle) = ((1 / 2 : ℝ) : Cercle) := ht
    have h2 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩).mp h1.symm
    norm_num at h2
  rw [h, interior_empty]

/-- « No perfect continuum can be defined by a dyadic relation » (RLT 250). Sur l'anneau, une
relation entre deux points qui ne fait pas d'exception, c'est-à-dire qui ne change pas quand
l'anneau tourne, et qui n'a jamais lieu dans les deux sens à la fois, laisse indécis deux points
pourtant pleinement distincts : un point et son opposé. -/
theorem pas_de_relation_dyadique (avant : Point → Point → Opens ℝ)
    (tourner : ∀ a b c, avant (a + c) (b + c) = avant a b)
    (asym : ∀ a b, avant a b ⊓ avant b a = ⊥) :
    avant 0 oppose = ⊥ ∧ avant oppose 0 = ⊥ ∧ identite.eg 0 oppose = ⊥ := by
  have h1 : avant oppose 0 = avant 0 oppose := by
    have h := tourner 0 oppose oppose
    rwa [zero_add, demi_tour] at h
  have h2 : avant 0 oppose = ⊥ := by
    have h := asym 0 oppose
    rwa [h1, inf_idem] at h
  exact ⟨h2, h1.trans h2, oppose_distinct⟩

/-! ### Marquer un point ouvre l'anneau en ligne -/

/-- Un réel, ramené entre 0 et 1. -/
def ramener (y : ℝ) : ℝ := (1 + PlacePotentielle.aplatir y) / 2

theorem ramener_croit : StrictMono ramener := by
  intro x y h
  have h1 := PlacePotentielle.aplatir_croit h
  show (1 + PlacePotentielle.aplatir x) / 2 < (1 + PlacePotentielle.aplatir y) / 2
  linarith

theorem ramener_bornes (y : ℝ) : 0 < ramener y ∧ ramener y < 1 := by
  have h := PlacePotentielle.aplatir_bornes y
  constructor
  · show 0 < (1 + PlacePotentielle.aplatir y) / 2
    linarith [h.1]
  · show (1 + PlacePotentielle.aplatir y) / 2 < 1
    linarith [h.2]

theorem ramener_continue : Continuous ramener :=
  (continuous_const.add PlacePotentielle.aplatir_continue).div_const 2

theorem ramener_atteint {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ramener ((2 * s - 1) / (1 - |2 * s - 1|)) = s := by
  show (1 + PlacePotentielle.aplatir ((2 * s - 1) / (1 - |2 * s - 1|))) / 2 = s
  rw [PlacePotentielle.aplatir_atteint (by linarith) (by linarith)]
  ring

/-- La position située, à partir de c, à la distance donnée par a. -/
def position (c : Point) (a : C(ℝ, ℝ)) : Point :=
  ⟨fun t => c t + ((ramener (a t) : ℝ) : Cercle),
    c.continuous.add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (ramener_continue.comp a.continuous))⟩

theorem position_apply (c : Point) (a : C(ℝ, ℝ)) (t : ℝ) :
    position c a t = c t + ((ramener (a t) : ℝ) : Cercle) := rfl

theorem position_ne (c : Point) (a : C(ℝ, ℝ)) (t : ℝ) : position c a t ≠ c t := by
  intro h
  have h1 : c t + ((ramener (a t) : ℝ) : Cercle) = c t + 0 := by
    rw [add_zero]
    exact h
  have h2 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    ⟨(ramener_bornes (a t)).1.le, (ramener_bornes (a t)).2⟩).mp (add_left_cancel h1)
  exact (ramener_bornes (a t)).1.ne' h2

theorem position_eq_iff (c : Point) (a b : C(ℝ, ℝ)) (t : ℝ) :
    position c a t = position c b t ↔ a t = b t := by
  constructor
  · intro h
    have h1 : ((ramener (a t) : ℝ) : Cercle) = ((ramener (b t) : ℝ) : Cercle) :=
      add_left_cancel (a := c t) h
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨(ramener_bornes (a t)).1.le, by rw [zero_add]; exact (ramener_bornes (a t)).2⟩
      ⟨(ramener_bornes (b t)).1.le, by rw [zero_add]; exact (ramener_bornes (b t)).2⟩).mp h1
    exact ramener_croit.injective h2
  · intro h
    rw [position_apply, position_apply, h]

/-- Vu de 0, l'ordre circulaire des positions comprises entre 0 et 1 est l'ordre des réels. -/
theorem sbtw_zero {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    SBtw.sbtw (0 : Cercle) (x : Cercle) (y : Cercle) ↔ x < y := by
  have h2 : toIcoMod (zero_lt_one' ℝ) 0 (y - 0) = y := by
    rw [sub_zero, toIcoMod_eq_self]
    exact ⟨hy.1.le, by rw [zero_add]; exact hy.2⟩
  have h3 : toIocMod (zero_lt_one' ℝ) 0 (x - 0) = x := by
    rw [sub_zero, toIocMod_eq_self]
    exact ⟨hx.1, by rw [zero_add]; exact hx.2.le⟩
  have h4 : Btw.btw ((0 : ℝ) : Cercle) (y : Cercle) (x : Cercle) ↔
      toIcoMod (zero_lt_one' ℝ) 0 (y - 0) ≤ toIocMod (zero_lt_one' ℝ) 0 (x - 0) :=
    QuotientAddGroup.btw_coe_iff'
  rw [h2, h3] at h4
  have h5 : Btw.btw (y : Cercle) (x : Cercle) (0 : Cercle) ↔ y ≤ x := btw_cyclic.trans h4
  rw [sbtw_iff_not_btw, h5, not_le]

theorem position_sbtw (c : Point) (a b : C(ℝ, ℝ)) (t : ℝ) :
    SBtw.sbtw (c t) (position c a t) (position c b t) ↔ a t < b t := by
  have h1 := sbtw_tourner 0 ((ramener (a t) : ℝ) : Cercle) ((ramener (b t) : ℝ) : Cercle) (c t)
  rw [zero_add, add_comm ((ramener (a t) : ℝ) : Cercle) (c t),
    add_comm ((ramener (b t) : ℝ) : Cercle) (c t)] at h1
  rw [position_apply, position_apply, h1, sbtw_zero (ramener_bornes _) (ramener_bornes _)]
  exact ramener_croit.lt_iff_lt

theorem position_atteinte (c f : Point) (hf : ∀ t, f t ≠ c t) : ∃ a, position c a = f := by
  have hd : ∀ t, f t - c t ≠ ((0 : ℝ) : Cercle) := fun t h => hf t (sub_eq_zero.mp h)
  let s : ℝ → ℝ := fun t => (AddCircle.equivIco (1 : ℝ) 0 (f t - c t)).1
  have hs : Continuous s := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fun t => f t - c t) t :=
      (f.continuous.sub c.continuous).continuousAt
    have h2 : ContinuousAt (fun x : Cercle => (AddCircle.equivIco (1 : ℝ) 0 x).1) (f t - c t) :=
      continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1 : ℝ) 0 (hd t))
    exact ContinuousAt.comp (f := fun t => f t - c t) h2 h1
  have hcoe : ∀ t, ((s t : ℝ) : Cercle) = f t - c t := fun t => AddCircle.coe_equivIco
  have hs01 : ∀ t, 0 < s t ∧ s t < 1 := by
    intro t
    have h1 : s t ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 (f t - c t)).2
    refine ⟨lt_of_le_of_ne h1.1 fun h => hd t ?_, by simpa using h1.2⟩
    rw [← hcoe t, ← h]
  have habs : ∀ t, 0 < 1 - |2 * s t - 1| := by
    intro t
    have h1 : |2 * s t - 1| < 1 :=
      abs_lt.mpr ⟨by linarith [(hs01 t).1], by linarith [(hs01 t).2]⟩
    linarith
  have hlin : Continuous fun t => 2 * s t - 1 := (continuous_const.mul hs).sub continuous_const
  refine ⟨⟨fun t => (2 * s t - 1) / (1 - |2 * s t - 1|),
    hlin.div (continuous_const.sub hlin.abs) fun t => (habs t).ne'⟩, ?_⟩
  apply ContinuousMap.ext
  intro t
  show c t + ((ramener ((2 * s t - 1) / (1 - |2 * s t - 1|)) : ℝ) : Cercle) = f t
  rw [ramener_atteint (hs01 t).1 (hs01 t).2, hcoe t]
  abel

/-- Marquer un point ouvre l'anneau. Les points qui ne rencontrent jamais le point marqué c
forment une ligne : ils correspondent un à un aux points de la ligne cohésive de départ, avec les
mêmes degrés d'identité. Et la relation triadique, une fois c fixé, devient une relation entre
deux points : l'ordre de cette ligne. -/
theorem marquer_ouvre (c : Point) :
    ∃ φ : C(ℝ, ℝ) ≃ {f : Point // ∀ t, f t ≠ c t},
      (∀ a b, identite.eg (φ a).1 (φ b).1 = PlaceEtCohesion.ident a b) ∧
      ∀ a b, entre c (φ a).1 (φ b).1 = PlaceEtCohesion.avant a b := by
  have hbij : Function.Bijective
      (fun a => ⟨position c a, position_ne c a⟩ : C(ℝ, ℝ) → {f : Point // ∀ t, f t ≠ c t}) := by
    constructor
    · intro a b hab
      have h : position c a = position c b := congrArg Subtype.val hab
      apply ContinuousMap.ext
      intro t
      exact (position_eq_iff c a b t).mp (DFunLike.congr_fun h t)
    · rintro ⟨f, hf⟩
      obtain ⟨a, ha⟩ := position_atteinte c f hf
      exact ⟨a, Subtype.ext ha⟩
  refine ⟨Equiv.ofBijective _ hbij, fun a b => ?_, fun a b => ?_⟩
  · apply Opens.ext
    show interior {t : ℝ | position c a t = position c b t} = interior {t : ℝ | a t = b t}
    have h : {t : ℝ | position c a t = position c b t} = {t : ℝ | a t = b t} := by
      ext t
      exact position_eq_iff c a b t
    rw [h]
  · apply Opens.ext
    show interior {t : ℝ | SBtw.sbtw (c t) (position c a t) (position c b t)} =
      {t : ℝ | a t < b t}
    have h : {t : ℝ | SBtw.sbtw (c t) (position c a t) (position c b t)} =
        {t : ℝ | a t < b t} := by
      ext t
      exact position_sbtw c a b t
    rw [h]
    exact (isOpen_lt a.continuous b.continuous).interior_eq

/-! ### Une marque partage la ligne ; elle ne partage pas l'anneau -/

/-- L'identité d'une collection, restreinte à une partie de ses individus. -/
def restreindre {H A : Type*} [HeytingAlgebra H] (I : Fusion.Identite H A) (p : A → Prop) :
    Fusion.Identite H {a // p a} where
  eg a b := I.eg a.1 b.1
  refl a := I.refl a.1
  symm a b := I.symm a.1 b.1
  trans a b c := I.trans a.1 b.1 c.1

/-- Une fois un point marqué sur l'anneau, les autres restent d'un seul tenant. -/
theorem une_marque_ne_partage_pas (c : Point) :
    Cohesion.Indivisible (restreindre identite fun f => ∀ t, f t ≠ c t) := by
  obtain ⟨φ, h1, -⟩ := marquer_ouvre c
  refine Cohesion.indivisible_si_relies _ (fun _ _ => PlaceEtCohesion.occasions_connexes) ?_
  intro x y
  obtain ⟨h, -, h2, h3⟩ := PlaceEtCohesion.recoller_explicite (φ.symm x) (φ.symm y)
  refine ⟨φ h, ?_, ?_⟩
  · show identite.eg x.1 (φ h).1 ≠ ⊥
    rw [← h1, φ.apply_symm_apply] at h2
    exact h2
  · show identite.eg (φ h).1 y.1 ≠ ⊥
    rw [← h1, φ.apply_symm_apply] at h3
    exact h3

/-- Sur la ligne, au contraire, une seule marque partage les autres points en deux groupes, ceux
qui sont avant et ceux qui sont après, sans reste et sans partage. -/
theorem une_marque_partage_la_ligne (d : C(ℝ, ℝ)) :
    ¬ Cohesion.Indivisible
      (restreindre PlacePotentielle.etage.identite fun f : C(ℝ, ℝ) => ∀ t, f t ≠ d t) := by
  intro hI
  have hP : ∀ x y : {f : C(ℝ, ℝ) // ∀ t, f t ≠ d t},
      PlaceEtCohesion.avant x.1 d ⊓ PlaceEtCohesion.ident x.1 y.1 ≤
        PlaceEtCohesion.avant y.1 d := by
    intro x y t ht
    have h1 : x.1 t < d t := (Opens.mem_inf.mp ht).1
    have h2 : x.1 t = y.1 t := interior_subset (Opens.mem_inf.mp ht).2
    show y.1 t < d t
    rw [← h2]
    exact h1
  have hQ : ∀ x y : {f : C(ℝ, ℝ) // ∀ t, f t ≠ d t},
      PlaceEtCohesion.avant d x.1 ⊓ PlaceEtCohesion.ident x.1 y.1 ≤
        PlaceEtCohesion.avant d y.1 := by
    intro x y t ht
    have h1 : d t < x.1 t := (Opens.mem_inf.mp ht).1
    have h2 : x.1 t = y.1 t := interior_subset (Opens.mem_inf.mp ht).2
    show d t < y.1 t
    rw [← h2]
    exact h1
  have htop : ∀ x : {f : C(ℝ, ℝ) // ∀ t, f t ≠ d t},
      PlaceEtCohesion.avant x.1 d ⊔ PlaceEtCohesion.avant d x.1 = ⊤ := by
    intro x
    rw [eq_top_iff]
    intro t _
    rw [Opens.mem_sup]
    exact lt_or_gt_of_ne (x.2 t)
  have hbot : ∀ x : {f : C(ℝ, ℝ) // ∀ t, f t ≠ d t},
      PlaceEtCohesion.avant x.1 d ⊓ PlaceEtCohesion.avant d x.1 = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro t ht
    have h1 : x.1 t < d t := (Opens.mem_inf.mp ht).1
    have h2 : d t < x.1 t := (Opens.mem_inf.mp ht).2
    exact absurd h2 (lt_asymm h1)
  have hc : Continuous fun t => d t - 1 := d.continuous.sub continuous_const
  have hc' : Continuous fun t => d t + 1 := d.continuous.add continuous_const
  rcases hI _ _ hP hQ htop hbot with h | h
  · have h1 := (PlaceEtCohesion.avant_top _ _).mp
      (h ⟨⟨fun t => d t + 1, hc'⟩, fun t => (lt_add_one (d t)).ne'⟩) 0
    have h2 : d 0 + 1 < d 0 := h1
    linarith
  · have h1 := (PlaceEtCohesion.avant_top _ _).mp
      (h ⟨⟨fun t => d t - 1, hc⟩, fun t => (sub_one_lt (d t)).ne⟩) 0
    have h2 : d 0 < d 0 - 1 := h1
    linarith

/-! ### Le théorème 47 de Peirce -/

/-- Une ligne revient sur elle-même si un point ôté, quel qu'il soit, ne la sépare pas. -/
def RevientSurElleMeme (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsPreconnected ({x}ᶜ : Set X)

theorem cercle_revient : RevientSurElleMeme Cercle := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : ({(a : Cercle)}ᶜ : Set Cercle) = (fun b : ℝ => (b : Cercle)) '' Set.Ioo a (a + 1) := by
    ext y
    constructor
    · intro hy
      have h1 : y ∈ (fun b : ℝ => (b : Cercle)) '' Set.Ico a (a + 1) := by
        have h2 := AddCircle.coe_image_Ico_eq (1 : ℝ) a
        rw [h2]
        exact Set.mem_univ y
      obtain ⟨b, hb, hby⟩ := h1
      refine ⟨b, ⟨lt_of_le_of_ne hb.1 ?_, hb.2⟩, hby⟩
      intro hab
      apply hy
      show y = (a : Cercle)
      rw [hab]
      exact hby.symm
    · rintro ⟨b, hb, rfl⟩ h
      have h1 : (b : Cercle) = (a : Cercle) := h
      have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨hb.1.le, hb.2⟩ ⟨le_refl a, by linarith⟩).mp h1
      exact hb.1.ne' h2
  rw [h]
  exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

theorem droite_ne_revient_pas : ¬ RevientSurElleMeme ℝ := by
  intro h
  have h1 : Set.Icc (-1 : ℝ) 1 ⊆ ({0}ᶜ : Set ℝ) :=
    (h 0).Icc_subset (fun h2 => by have h3 : (-1 : ℝ) = 0 := h2; norm_num at h3)
      (fun h2 => by have h3 : (1 : ℝ) = 0 := h2; norm_num at h3)
  have h2 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := h1 ⟨by norm_num, by norm_num⟩
  exact h2 rfl

/-- « Every continuum without singularities returns into itself » (NEM 2:184, théorème 47).
La démonstration de Peirce suppose que la ligne contient ses limites. Sans cette clause, la ligne
de l'analyse est un contre-exemple : elle n'a pas de singularité topique, et elle ne revient pas
sur elle-même. -/
theorem theoreme_47_sans_limites :
    (∀ a b c d : ℝ, a < b → c < d → Connexion.MemeMode (Set.Ioo a b) (Set.Ioo c d)) ∧
      ¬ RevientSurElleMeme ℝ :=
  ⟨fun _ _ _ _ hab hcd => Connexion.droite_sans_singularite hab hcd, droite_ne_revient_pas⟩

end

end Anneau
