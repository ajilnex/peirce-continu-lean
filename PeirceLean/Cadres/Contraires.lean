import Mathlib

/-!
  Une qualité, son contraire et leur maximum. Enquête E020.

  En 1898 (manuscrit 942, NEM 4:127-137), Peirce décrit le continu des qualités possibles. Une
  qualité qui diminue jusqu'à zéro continue en une qualité contraire. Si le continu n'a pas de bord,
  les deux contraires ont le même maximum. La logique le refuse, parce qu'elle oppose le oui et le
  non. Elle ajoute alors au continu une seconde moitié.

  On montre que trois exigences ne tiennent jamais ensemble : pas de bord, des contraires distincts
  à leur maximum, chaque qualité une seule fois. On compare ensuite les deux façons de raccorder la
  seconde moitié à la première.
-/

open Filter Topology Set

namespace Contraires

/-! ### Une seule ligne : le zéro, une qualité, sa contraire -/

/-- Un point d'une ligne en est un *bord* s'il a des voisinages aussi petits qu'on veut, qui restent
d'un seul tenant quand on ôte ce point. Un mobile n'en part alors que d'un côté. -/
def Bord {L : Type*} [TopologicalSpace L] (x : L) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsConnected (W \ {x})

/-- Une *ligne de variation* : les degrés d'une qualité (les nombres positifs), le zéro, les degrés
de la qualité contraire (les nombres négatifs), et le maximum absolu de chacune. -/
structure Variation (L : Type*) [TopologicalSpace L] where
  degre : ℝ → L
  ouverte : IsOpenEmbedding degre
  haut : L
  bas : L
  vers_haut : Tendsto degre atTop (𝓝 haut)
  vers_bas : Tendsto degre atBot (𝓝 bas)
  haut_infini : haut ∉ range degre
  bas_infini : bas ∉ range degre
  tout : ∀ x, x ∈ range degre ∨ x = haut ∨ x = bas

/-- Le maximum d'une qualité est un bord si, et seulement si, sa contraire a un autre maximum. -/
theorem bord_ssi_distincts {L : Type*} [TopologicalSpace L] [T2Space L] (v : Variation L) :
    Bord v.haut ↔ v.haut ≠ v.bas := by
  constructor
  · intro h heq
    have h0 : v.haut ≠ v.degre 0 := fun e => v.haut_infini ⟨0, e.symm⟩
    obtain ⟨W, hWU, hW, hc⟩ := h {v.degre 0}ᶜ (isOpen_compl_singleton.mem_nhds h0)
    have hne : ∀ t, v.degre t ∉ ({v.haut} : Set L) := fun t e =>
      v.haut_infini ⟨t, mem_singleton_iff.mp e⟩
    have h1 : ((W \ {v.haut}) ∩ v.degre '' Ioi 0).Nonempty := by
      obtain ⟨t, ht, ht0⟩ :=
        ((v.vers_haut.eventually_mem hW).and (eventually_gt_atTop (0 : ℝ))).exists
      exact ⟨v.degre t, ⟨ht, hne t⟩, mem_image_of_mem _ (mem_Ioi.mpr ht0)⟩
    have h2 : ((W \ {v.haut}) ∩ v.degre '' Iio 0).Nonempty := by
      have h3 : Tendsto v.degre atBot (𝓝 v.haut) := by
        rw [heq]
        exact v.vers_bas
      obtain ⟨t, ht, ht0⟩ := ((h3.eventually_mem hW).and (eventually_lt_atBot (0 : ℝ))).exists
      exact ⟨v.degre t, ⟨ht, hne t⟩, mem_image_of_mem _ (mem_Iio.mpr ht0)⟩
    have h4 : W \ {v.haut} ⊆ v.degre '' Ioi 0 ∪ v.degre '' Iio 0 := by
      rintro x ⟨hxW, hx⟩
      rcases v.tout x with ⟨t, rfl⟩ | rfl | rfl
      · rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact Or.inr (mem_image_of_mem _ (mem_Iio.mpr ht))
        · exact absurd (mem_singleton _) ((mem_compl_iff _ _).mp (hWU hxW))
        · exact Or.inl (mem_image_of_mem _ (mem_Ioi.mpr ht))
      · exact absurd (mem_singleton _) hx
      · exact absurd (mem_singleton_iff.mpr heq.symm) hx
    obtain ⟨x, -, hxs, hxt⟩ := hc.isPreconnected _ _ (v.ouverte.isOpenMap _ isOpen_Ioi)
      (v.ouverte.isOpenMap _ isOpen_Iio) h4 h1 h2
    obtain ⟨s, hs, rfl⟩ := hxs
    obtain ⟨t, ht, hst⟩ := hxt
    have h5 : t = s := v.ouverte.injective hst
    have h6 : (0 : ℝ) < s := mem_Ioi.mp hs
    have h7 : t < 0 := mem_Iio.mp ht
    linarith
  · intro hne U hU
    obtain ⟨a, ha⟩ := eventually_atTop.mp (v.vers_haut.eventually_mem hU)
    refine ⟨insert v.haut (v.degre '' Ioi a), ?_, ?_, ?_⟩
    · intro x hx
      rcases (mem_insert_iff).mp hx with rfl | hx
      · exact mem_of_mem_nhds hU
      · obtain ⟨t, ht, rfl⟩ := hx
        exact ha t (le_of_lt (mem_Ioi.mp ht))
    · obtain ⟨N, N', hN, hN', hxN, hxN', hd⟩ := t2_separation hne
      obtain ⟨b, hb⟩ := eventually_atBot.mp (v.vers_bas.eventually_mem (hN'.mem_nhds hxN'))
      have hK : IsClosed (v.degre '' Icc b a) :=
        (isCompact_Icc.image v.ouverte.continuous).isClosed
      have hK' : v.haut ∉ v.degre '' Icc b a := by
        rintro ⟨t, -, e⟩
        exact v.haut_infini ⟨t, e⟩
      refine mem_of_superset (inter_mem (hN.mem_nhds hxN) (hK.isOpen_compl.mem_nhds hK')) ?_
      rintro x ⟨hx, hx'⟩
      rcases v.tout x with ⟨t, rfl⟩ | rfl | rfl
      · rcases lt_or_ge a t with h | h
        · exact mem_insert_of_mem _ (mem_image_of_mem _ (mem_Ioi.mpr h))
        · rcases le_total t b with h' | h'
          · exact absurd (hb t h') (disjoint_left.mp hd hx)
          · exact absurd (mem_image_of_mem _ (mem_Icc.mpr ⟨h', h⟩)) ((mem_compl_iff _ _).mp hx')
      · exact mem_insert _ _
      · exact absurd hxN' (disjoint_left.mp hd hx)
    · have h1 : insert v.haut (v.degre '' Ioi a) \ {v.haut} = v.degre '' Ioi a := by
        rw [insert_sdiff_of_mem _ (mem_singleton _)]
        refine sdiff_singleton_eq_self ?_
        rintro ⟨t, -, e⟩
        exact v.haut_infini ⟨t, e⟩
      rw [h1]
      exact isConnected_Ioi.image _ v.ouverte.continuous.continuousOn

/-- Premier cas : le segment. Les contraires y ont deux maxima, et ce sont des bords. -/
noncomputable def segment : Variation EReal where
  degre := Real.toEReal
  ouverte := EReal.isOpenEmbedding_coe
  haut := ⊤
  bas := ⊥
  vers_haut := EReal.tendsto_coe_atTop
  vers_bas := EReal.tendsto_coe_atBot
  haut_infini := by
    rintro ⟨t, ht⟩
    exact EReal.coe_ne_top t ht
  bas_infini := by
    rintro ⟨t, ht⟩
    exact EReal.coe_ne_bot t ht
  tout := by
    intro x
    induction x with
    | bot => exact Or.inr (Or.inr rfl)
    | coe t => exact Or.inl ⟨t, rfl⟩
    | top => exact Or.inr (Or.inl rfl)

theorem segment_a_un_bord : Bord segment.haut :=
  (bord_ssi_distincts segment).mpr (top_ne_bot (α := EReal))

/-- Second cas : la ligne fermée. Elle n'a pas de bord, et les contraires y ont le même maximum. -/
noncomputable def fermee : Variation (OnePoint ℝ) where
  degre := OnePoint.some
  ouverte := OnePoint.isOpenEmbedding_coe
  haut := OnePoint.infty
  bas := OnePoint.infty
  vers_haut := by
    have h := OnePoint.tendsto_coe_infty (X := ℝ)
    rw [coclosedCompact_eq_cocompact] at h
    exact h.mono_left atTop_le_cocompact
  vers_bas := by
    have h := OnePoint.tendsto_coe_infty (X := ℝ)
    rw [coclosedCompact_eq_cocompact] at h
    exact h.mono_left atBot_le_cocompact
  haut_infini := OnePoint.infty_notMem_range_coe
  bas_infini := OnePoint.infty_notMem_range_coe
  tout := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inr (Or.inl rfl)
    | coe t => exact Or.inl ⟨t, rfl⟩

theorem fermee_sans_bord : ¬ Bord fermee.haut :=
  fun h => (bord_ssi_distincts fermee).mp h rfl

/-! ### Toutes les lignes à la fois

Un vecteur de longueur 1 est une qualité prise sans son degré, et le vecteur opposé est la qualité
contraire. Le nombre de dimensions n'est pas fixé. -/

variable {V : Type*} [NormedAddCommGroup V]

/-- Le continu doublé. Un point est donné par un vecteur et une hauteur. La première région est
celle des hauteurs positives, et la seconde celle des hauteurs négatives. -/
def Double (V : Type*) [NormedAddCommGroup V] : Type _ :=
  {x : V × ℝ // ‖x.1‖ ^ 2 + x.2 ^ 2 = 1}

instance : TopologicalSpace (Double V) := instTopologicalSpaceSubtype

/-- Les maxima absolus sont les points de hauteur nulle. -/
def maxima (V : Type*) [NormedAddCommGroup V] : Set (Double V) := {x | x.1.2 = 0}

/-- Premier raccord entre les deux régions : le point diamétralement opposé. -/
def oppose (x : Double V) : Double V := ⟨(-x.1.1, -x.1.2), by simpa using x.2⟩

/-- Second raccord : l'image dans un miroir placé aux maxima. -/
def miroir (x : Double V) : Double V := ⟨(x.1.1, -x.1.2), by simpa using x.2⟩

/-- Le miroir ne laisse en place que les maxima. Une qualité portée au degré infini est la seule qui
ne se distingue pas de son image. -/
theorem miroir_fixe (x : Double V) : miroir x = x ↔ x ∈ maxima V := by
  constructor
  · intro h
    have h2 : -x.1.2 = x.1.2 := congrArg (fun y : Double V => y.1.2) h
    show x.1.2 = 0
    linarith
  · intro h
    have h2 : x.1.2 = 0 := h
    refine Subtype.ext (Prod.ext rfl ?_)
    show -x.1.2 = x.1.2
    rw [h2, neg_zero]

variable [NormedSpace ℝ V]

/-- Une qualité qui serait sa propre contraire serait nulle. -/
theorem nulle_si_contraire {v : V} (h : -v = v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel v
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Le premier raccord ne laisse aucun point en place. -/
theorem oppose_sans_point_fixe (x : Double V) : oppose x ≠ x := by
  intro h
  have h1 : -x.1.1 = x.1.1 := congrArg (fun y : Double V => y.1.1) h
  have h2 : -x.1.2 = x.1.2 := congrArg (fun y : Double V => y.1.2) h
  have h3 : x.1.1 = 0 := nulle_si_contraire h1
  have h4 : x.1.2 = 0 := by linarith
  have h5 := x.2
  rw [h3, h4] at h5
  norm_num at h5

/-- La ligne de variation complète d'une qualité `v`. Elle part du zéro, atteint le maximum de `v`
au quart du tour, entre dans la seconde région, revient à un zéro à la moitié du tour, puis parcourt
de même la qualité contraire. -/
noncomputable def ligne (v : V) (hv : ‖v‖ = 1) (a : ℝ) : Double V :=
  ⟨(Real.sin a • v, Real.cos a), by
    show ‖Real.sin a • v‖ ^ 2 + Real.cos a ^ 2 = 1
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq a⟩

theorem ligne_continue (v : V) (hv : ‖v‖ = 1) : Continuous (ligne v hv) :=
  Continuous.subtype_mk ((Real.continuous_sin.smul continuous_const).prodMk Real.continuous_cos) _

/-- Première lecture : on voit les deux régions depuis le centre, sur un même plan. C'est la
projection gnomonique dont parle Peirce (NEM 4:131). -/
noncomputable def lecture_opposee (x : Double V) : V := (x.1.2)⁻¹ • x.1.1

/-- Seconde lecture : la seconde région est l'image de la première dans le miroir (NEM 4:133). -/
noncomputable def lecture_miroir (x : Double V) : V := |x.1.2|⁻¹ • x.1.1

theorem lecture_opposee_stable (x : Double V) : lecture_opposee (oppose x) = lecture_opposee x := by
  show (-x.1.2)⁻¹ • (-x.1.1) = (x.1.2)⁻¹ • x.1.1
  rw [inv_neg, neg_smul, smul_neg, neg_neg]

theorem lecture_miroir_stable (x : Double V) : lecture_miroir (miroir x) = lecture_miroir x := by
  show |-x.1.2|⁻¹ • x.1.1 = |x.1.2|⁻¹ • x.1.1
  rw [abs_neg]

/-- Avant le maximum, les deux lectures donnent la même qualité, au même degré. -/
theorem avant_le_maximum (v : V) (hv : ‖v‖ = 1) {a : ℝ} (h0 : 0 < a) (h1 : a < Real.pi / 2) :
    0 < Real.tan a ∧ lecture_opposee (ligne v hv a) = Real.tan a • v ∧
      lecture_miroir (ligne v hv a) = Real.tan a • v := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1, ?_, ?_⟩
  · show (Real.cos a)⁻¹ • (Real.sin a • v) = Real.tan a • v
    rw [smul_smul, Real.tan_eq_sin_div_cos, div_eq_inv_mul]
  · show |Real.cos a|⁻¹ • (Real.sin a • v) = Real.tan a • v
    rw [abs_of_pos hc, smul_smul, Real.tan_eq_sin_div_cos, div_eq_inv_mul]

/-- Après le maximum, la première lecture donne la qualité contraire, et la seconde donne encore la
même qualité. -/
theorem apres_le_maximum (v : V) (hv : ‖v‖ = 1) {a : ℝ} (h0 : Real.pi / 2 < a)
    (h1 : a < Real.pi) : ∃ s : ℝ, 0 < s ∧ lecture_opposee (ligne v hv a) = s • (-v) ∧
      lecture_miroir (ligne v hv a) = s • v := by
  have hc : Real.cos a < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h1
  refine ⟨(-Real.cos a)⁻¹ * Real.sin a, mul_pos (inv_pos.mpr (neg_pos.mpr hc)) hs, ?_, ?_⟩
  · show (Real.cos a)⁻¹ • (Real.sin a • v) = ((-Real.cos a)⁻¹ * Real.sin a) • (-v)
    rw [smul_smul, smul_neg, ← neg_smul, inv_neg, neg_mul, neg_neg]
  · show |Real.cos a|⁻¹ • (Real.sin a • v) = ((-Real.cos a)⁻¹ * Real.sin a) • v
    rw [abs_of_neg hc, smul_smul]

/-- L'argument de Peirce (NEM 4:133). Si la qualité change continûment le long de la ligne, et n'est
jamais que `v` ou sa contraire, elle est encore `v` au-delà du maximum. -/
theorem meme_qualite {v : V} (qualite : ℝ → V) (hc : ContinuousOn qualite (Ioo 0 Real.pi))
    (h : ∀ a ∈ Ioo 0 Real.pi, qualite a = v ∨ qualite a = -v) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi)
    (hbv : qualite b = v) : ∀ a ∈ Ioo 0 Real.pi, qualite a = v := by
  intro a ha
  have hT : IsDiscrete ({v, -v} : Set V) := (Set.toFinite _).isDiscrete
  have h1 := isPreconnected_Ioo.constant_of_mapsTo hT hc (fun x hx => by simpa using h x hx) ha hb
  rw [h1, hbv]

/-! ### Le continu perissid, où l'on ne distingue pas un point de son opposé -/

/-- Le continu perissid. -/
def Perissid (V : Type*) [NormedAddCommGroup V] : Type _ := Quot fun x y : Double V => y = oppose x

instance : TopologicalSpace (Perissid V) := instTopologicalSpaceQuot

/-- Le passage du continu doublé au continu perissid. -/
def pli (x : Double V) : Perissid V := Quot.mk _ x

theorem pli_continu : Continuous (pli (V := V)) := continuous_quot_mk

/-- Dans le continu perissid, une qualité et sa contraire ont le même maximum (NEM 4:130). -/
theorem contraires_identiques (v : V) (hv : ‖v‖ = 1) :
    pli (ligne v hv (Real.pi / 2)) = pli (ligne v hv (-(Real.pi / 2))) := by
  refine Quot.sound (Subtype.ext (Prod.ext ?_ ?_))
  · show Real.sin (-(Real.pi / 2)) • v = -(Real.sin (Real.pi / 2) • v)
    rw [Real.sin_neg, neg_smul]
  · show Real.cos (-(Real.pi / 2)) = -Real.cos (Real.pi / 2)
    rw [Real.cos_neg, Real.cos_pi_div_two, neg_zero]

/-- Dans le continu doublé, elles en ont deux. -/
theorem contraires_distincts (v : V) (hv : ‖v‖ = 1) :
    ligne v hv (Real.pi / 2) ≠ ligne v hv (-(Real.pi / 2)) := by
  intro h
  have h1 : Real.sin (Real.pi / 2) • v = Real.sin (-(Real.pi / 2)) • v :=
    congrArg (fun x : Double V => x.1.1) h
  rw [Real.sin_neg, Real.sin_pi_div_two, one_smul, neg_smul, one_smul] at h1
  rw [nulle_si_contraire h1.symm, norm_zero] at hv
  exact zero_ne_one hv

/-- Les maxima partagent le continu doublé en deux régions (NEM 4:132). -/
theorem deux_regions : ¬ IsPreconnected {x : Double V | x.1.2 ≠ 0} := by
  intro h
  have hc : Continuous fun x : Double V => x.1.2 := continuous_snd.comp continuous_subtypeVal
  obtain ⟨x, -, hx1, hx2⟩ := h {x | 0 < x.1.2} {x | x.1.2 < 0}
    (isOpen_lt continuous_const hc) (isOpen_lt hc continuous_const)
    (fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr h
      · exact Or.inl h)
    ⟨⟨(0, 1), by simp⟩, one_ne_zero, by show (0 : ℝ) < 1; norm_num⟩
    ⟨⟨(0, -1), by simp⟩, neg_ne_zero.mpr one_ne_zero, by show (-1 : ℝ) < 0; norm_num⟩
  exact lt_asymm (show 0 < x.1.2 from hx1) (show x.1.2 < 0 from hx2)

/-- La place d'une qualité `v`, prise avec son degré, dans la première région. -/
noncomputable def place (v : V) : Double V :=
  ⟨((√(1 + ‖v‖ ^ 2))⁻¹ • v, (√(1 + ‖v‖ ^ 2))⁻¹), by
    have h : 0 < 1 + ‖v‖ ^ 2 := by positivity
    show ‖(√(1 + ‖v‖ ^ 2))⁻¹ • v‖ ^ 2 + (√(1 + ‖v‖ ^ 2))⁻¹ ^ 2 = 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]
    field_simp
    ring⟩

theorem place_continue : Continuous (place (V := V)) := by
  have h : Continuous fun v : V => (√(1 + ‖v‖ ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun v => ?_
    positivity
  exact Continuous.subtype_mk ((h.smul continuous_id).prodMk h) _

theorem place_lecture {x : Double V} (h : 0 < x.1.2) : place (lecture_opposee x) = x := by
  have h1 : 1 + ‖(x.1.2)⁻¹ • x.1.1‖ ^ 2 = (x.1.2)⁻¹ ^ 2 := by
    have h2 : ‖x.1.1‖ ^ 2 = 1 - x.1.2 ^ 2 := by linarith [x.2]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2]
    field_simp
    ring
  have h3 : (√(1 + ‖(x.1.2)⁻¹ • x.1.1‖ ^ 2))⁻¹ = x.1.2 := by
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr h.le), inv_inv]
  refine Subtype.ext (Prod.ext ?_ h3)
  show (√(1 + ‖(x.1.2)⁻¹ • x.1.1‖ ^ 2))⁻¹ • ((x.1.2)⁻¹ • x.1.1) = x.1.1
  rw [h3, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- Dans le continu perissid, les degrés finis ne forment qu'une seule région : les maxima ne le
partagent pas. -/
theorem une_region : IsPreconnected (pli '' {x : Double V | x.1.2 ≠ 0}) := by
  have h1 : pli '' {x : Double V | x.1.2 ≠ 0} = (fun v : V => pli (place v)) '' univ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases lt_or_gt_of_ne hx with h | h
      · refine ⟨lecture_opposee (oppose x), mem_univ _, ?_⟩
        have h2 : 0 < (oppose x).1.2 := neg_pos.mpr h
        show pli (place (lecture_opposee (oppose x))) = pli x
        rw [place_lecture h2]
        have h3 : pli x = pli (oppose x) := Quot.sound rfl
        exact h3.symm
      · refine ⟨lecture_opposee x, mem_univ _, ?_⟩
        show pli (place (lecture_opposee x)) = pli x
        rw [place_lecture h]
    · rintro ⟨v, -, rfl⟩
      refine ⟨place v, ?_, rfl⟩
      have h : 0 < 1 + ‖v‖ ^ 2 := by positivity
      exact inv_ne_zero (Real.sqrt_pos.mpr h).ne'
  rw [h1]
  exact (convex_univ (𝕜 := ℝ) (E := V)).isPreconnected.image _
    (pli_continu.comp place_continue).continuousOn

/-! ### Dire laquelle est le oui -/

/-- Dès que les qualités ont plus d'une dimension, aucune règle continue ne dit, de chaque paire de
contraires, laquelle est le oui. -/
theorem pas_de_cote (h : 1 < Module.rank ℝ V) (oui : V → Bool)
    (hc : ContinuousOn oui (Metric.sphere 0 1)) :
    ¬ ∀ v ∈ Metric.sphere (0 : V) 1, oui (-v) = !oui v := by
  intro hn
  have hS := isConnected_sphere h (0 : V) zero_le_one
  obtain ⟨v, hv⟩ := hS.nonempty
  have hv' : -v ∈ Metric.sphere (0 : V) 1 := by simpa using hv
  have h1 : oui (-v) = oui v := hS.isPreconnected.constant hc hv' hv
  rw [hn v hv] at h1
  cases hb : oui v <;> rw [hb] at h1 <;> exact absurd h1 (by decide)

/-! ### Le degré comme mesure de la distinction -/

/-- Au degré t, deux qualités sont t fois plus distantes qu'au degré 1. Au degré zéro, toutes n'en
font qu'une (NEM 4:128). -/
theorem distinction (v w : V) {t : ℝ} (ht : 0 ≤ t) : ‖t • v - t • w‖ = t * ‖v - w‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

/-- Quand le degré croît sans fin, deux qualités différentes s'éloignent sans fin. -/
theorem separees_a_l_infini {v w : V} (h : v ≠ w) :
    Tendsto (fun t : ℝ => ‖t • v - t • w‖) atTop atTop := by
  have h1 : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine (tendsto_id.atTop_mul_const h1).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (distinction v w ht).symm

end Contraires
