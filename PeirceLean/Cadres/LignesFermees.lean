import PeirceLean.Cadres.LoiReguliere

/-!
  Une surface, comme loi de relation entre ses lignes fermées. Enquête E019.

  Vers 1895, Peirce distingue les surfaces par la façon dont s'y coupent les lignes qui reviennent
  sur elles-mêmes (NEM 2:178-183). Sur une surface *artiad*, deux de ces lignes se coupent toujours
  un nombre pair de fois, si l'on met à part l'effet des anses. Sur une surface *perissid*, comme le
  plan de la perspective, celles d'une certaine sorte se coupent toujours un nombre impair de fois.
  Il donne aussi un critère. Sur la surface d'un anneau, trois lignes se coupent deux à deux un
  nombre impair de fois, et aucune quatrième ne coupe ainsi les trois autres. « Hence, the surface
  is artiad; for in the case of a perissid surface there is no such limit to the number of such
  lines » (NEM 2:178). Un manuscrit plus ancien en faisait la définition même de *perissad*
  (NEM 2:283).

  On ne garde ici que cette relation. Une ligne fermée ne compte que par la parité du nombre de ses
  rencontres avec les autres. Deux lignes qu'aucune autre ne distingue comptent pour une. On ajoute
  deux lignes en les prenant ensemble, et une ligne prise deux fois ne compte pour rien. Une ligne
  se coupe elle-même un nombre impair de fois quand elle coupe ainsi une voisine, c'est-à-dire
  elle-même déplacée à peine. La *cyclose* est le nombre de lignes qu'il faut pour composer toutes
  les autres.

  Ce que ce fichier démontre :
  - le critère de Peirce est juste, et la limite se calcule. Sur une surface artiad, on trouve
    autant de lignes qui se coupent deux à deux un nombre impair de fois que la cyclose plus une, et
    jamais davantage. Sur une surface perissid, il n'y a pas de limite ;
  - toute surface se compose de deux espèces de pièces, le ruban à demi tordu et l'anse. Trois
    rubans valent un ruban et une anse. Il y a donc trois familles : des anses seules ; un ruban et
    des anses ; deux rubans et des anses ;
  - Peirce ne nomme que les deux premières (RLT 251, CP 5.490). Sa liste est pourtant complète dans
    l'espace où il se place, celui de la perspective : la ligne où un plan coupe la surface impose
    une cyclose impaire ;
  - les lignes d'une surface qui ne comptent pas pour rien se valent toutes, sans exception, si et
    seulement si la surface est artiad ou si sa cyclose est au plus un. La seule surface perissid
    sans exception est donc la plus simple, le plan de la perspective ;
  - la loi des lignes fermées d'une surface est inépuisable. On ne la coupe pas, tant que rien n'est
    marqué, si et seulement si la surface est artiad. Elle n'est régulière que si aucune ligne n'y
    compte, comme sur la sphère ;
  - des liens quelconques, en nombre fini, sont toujours ceux de lignes fermées d'une surface. Ce
    qui distingue une surface d'une relation quelconque est donc sa cyclose, qui les limite.
-/

namespace LignesFermees

open LoiGenerale

noncomputable section

/-- La cyclose : combien de lignes fermées il faut pour composer toutes les autres. -/
local notation "cyclose" V:max => Module.finrank (ZMod 2) V

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-! ### Des lignes fermées, et la parité de leurs rencontres -/

/-- Un nombre de rencontres est pair ou impair. On ne compte rien d'autre. -/
theorem pair_ou_impair : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide

/-- Une ligne prise deux fois ne compte pour rien. -/
theorem deux_fois (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem pair_nul (k : ℕ) : ((2 * k : ℕ) : ZMod 2) = 0 := by
  rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

/-- Les lignes fermées d'une surface, et la parité du nombre de leurs rencontres. Une ligne n'est
ici que ce que ses rencontres font d'elle : si elle coupe toutes les autres un nombre pair de fois,
elle ne compte pour rien. -/
structure Rencontres (V : Type) [AddCommGroup V] [Module (ZMod 2) V] where
  croise : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2
  reciproque : ∀ x y, croise x y = croise y x
  visible : ∀ x, (∀ y, croise x y = 0) → x = 0

/-- Surface *artiad* : toute ligne fermée coupe ses voisines un nombre pair de fois. Les autres
surfaces sont *perissid*. -/
def Artiade (R : Rencontres V) : Prop := ∀ x, R.croise x x = 0

/-- Une ligne qui compte en coupe une autre un nombre impair de fois. -/
theorem rencontree (R : Rencontres V) {x : V} (hx : x ≠ 0) : ∃ y, R.croise x y = 1 := by
  by_contra h
  exact hx (R.visible x fun y => (pair_ou_impair _).resolve_right fun h1 => h ⟨y, h1⟩)

/-- Sur une surface perissid, une ligne coupe ses voisines un nombre impair de fois. -/
theorem perissade {R : Rencontres V} (h : ¬ Artiade R) : ∃ x, R.croise x x = 1 := by
  by_contra h1
  exact h fun x => (pair_ou_impair _).resolve_right fun h2 => h1 ⟨x, h2⟩

/-! ### Ôter une pièce -/

/-- On ne garde que les lignes de W, pourvu qu'elles se distinguent encore entre elles. -/
def reste (R : Rencontres V) (W : Submodule (ZMod 2) V)
    (h : ∀ z : V, ∃ w ∈ W, ∀ x ∈ W, R.croise x z = R.croise x w) : Rencontres W where
  croise := R.croise.domRestrict₁₂ W W
  reciproque := fun x y => R.reciproque x y
  visible := by
    intro x hx
    refine Subtype.ext (R.visible x fun z => ?_)
    obtain ⟨w, hw, e⟩ := h z
    rw [e x x.2]
    exact hx ⟨w, hw⟩

theorem cyclose_reste [Module.Finite (ZMod 2) V] {T : Type} [AddCommGroup T] [Module (ZMod 2) T]
    (φ : V →ₗ[ZMod 2] T) (h : Function.Surjective φ) :
    cyclose (LinearMap.ker φ) + cyclose T = cyclose V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at h1
  omega

/-- Ôter un ruban. Les lignes qui ne coupent pas son âme e font une surface, dont la cyclose a
baissé d'un. -/
theorem ote_ruban [Module.Finite (ZMod 2) V] (R : Rencontres V) {e : V}
    (he : R.croise e e = 1) :
    ∃ (W : Submodule (ZMod 2) V) (RW : Rencontres W),
      (∀ x y : W, RW.croise x y = R.croise x y) ∧ (∀ x : V, x ∈ W ↔ R.croise e x = 0) ∧
      cyclose W + 1 = cyclose V := by
  refine ⟨LinearMap.ker (R.croise e), reste R _ fun z => ?_, fun _ _ => rfl,
    fun x => LinearMap.mem_ker, ?_⟩
  · refine ⟨z + R.croise e z • e, LinearMap.mem_ker.mpr ?_, fun x hx => ?_⟩
    · rw [map_add, map_smul, he, smul_eq_mul, mul_one]
      exact CharTwo.add_self_eq_zero _
    · have h1 : R.croise x e = 0 := (R.reciproque x e).trans (LinearMap.mem_ker.mp hx)
      rw [map_add, map_smul, h1, smul_zero, add_zero]
  · have h1 := cyclose_reste (R.croise e) fun s =>
      ⟨s • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩
    simpa using h1

/-- Ôter une anse. Les lignes qui ne coupent ni l'une ni l'autre des deux lignes qui en font le tour
font une surface, dont la cyclose a baissé de deux. -/
theorem ote_anse [Module.Finite (ZMod 2) V] (R : Rencontres V) {e f : V} (he : R.croise e e = 0)
    (hf : R.croise f f = 0) (hef : R.croise e f = 1) :
    ∃ (W : Submodule (ZMod 2) V) (RW : Rencontres W),
      (∀ x y : W, RW.croise x y = R.croise x y) ∧
      (∀ x : V, x ∈ W ↔ R.croise e x = 0 ∧ R.croise f x = 0) ∧ cyclose W + 2 = cyclose V := by
  have hfe : R.croise f e = 1 := (R.reciproque f e).trans hef
  have mem : ∀ x : V, x ∈ LinearMap.ker ((R.croise e).prod (R.croise f)) ↔
      R.croise e x = 0 ∧ R.croise f x = 0 := by
    intro x
    constructor
    · intro h
      have h' := LinearMap.mem_ker.mp h
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨h1, h2⟩
      exact LinearMap.mem_ker.mpr (Prod.ext h1 h2)
  refine ⟨LinearMap.ker ((R.croise e).prod (R.croise f)), reste R _ fun z => ?_,
    fun _ _ => rfl, mem, ?_⟩
  · refine ⟨z + R.croise f z • e + R.croise e z • f, (mem _).mpr ⟨?_, ?_⟩, fun x hx => ?_⟩
    · simp only [map_add, map_smul, he, hef, smul_eq_mul, mul_zero, mul_one, add_zero]
      exact CharTwo.add_self_eq_zero _
    · simp only [map_add, map_smul, hf, hfe, smul_eq_mul, mul_zero, mul_one, add_zero]
      exact CharTwo.add_self_eq_zero _
    · obtain ⟨h1, h2⟩ := (mem x).mp hx
      have h3 : R.croise x e = 0 := (R.reciproque x e).trans h1
      have h4 : R.croise x f = 0 := (R.reciproque x f).trans h2
      simp only [map_add, map_smul, h3, h4, smul_zero, add_zero]
  · have hs : Function.Surjective ((R.croise e).prod (R.croise f)) := by
      intro s
      have h1 : R.croise e (s.2 • e + s.1 • f) = s.1 := by
        simp only [map_add, map_smul, he, hef, smul_eq_mul, mul_zero, mul_one, zero_add]
      have h2 : R.croise f (s.2 • e + s.1 • f) = s.2 := by
        simp only [map_add, map_smul, hf, hfe, smul_eq_mul, mul_zero, mul_one, add_zero]
      exact ⟨s.2 • e + s.1 • f, Prod.ext h1 h2⟩
    have h3 := cyclose_reste _ hs
    have h4 : cyclose (ZMod 2 × ZMod 2) = 2 := by simp
    omega

/-! ### Deux espèces de pièces : le ruban à demi tordu et l'anse -/

/-- Une surface faite de rubans et d'anses. L'âme d'un ruban coupe ses voisines un nombre impair de
fois. Une anse a deux lignes qui en font le tour, l'une dans un sens et l'autre dans l'autre ; elles
se coupent une fois. Les lignes de deux pièces différentes ne se coupent pas. -/
structure Pieces (R : Rencontres V) (c : List V) (h : List (V × V)) : Prop where
  ruban : ∀ x ∈ c, R.croise x x = 1
  rubans : c.Pairwise fun x y => R.croise x y = 0
  anse : ∀ a ∈ h, R.croise a.1 a.1 = 0 ∧ R.croise a.2 a.2 = 0 ∧ R.croise a.1 a.2 = 1
  anses : h.Pairwise fun a a' => R.croise a.1 a'.1 = 0 ∧ R.croise a.1 a'.2 = 0 ∧
    R.croise a.2 a'.1 = 0 ∧ R.croise a.2 a'.2 = 0
  separes : ∀ x ∈ c, ∀ a ∈ h, R.croise x a.1 = 0 ∧ R.croise x a.2 = 0
  compte : cyclose V = c.length + 2 * h.length

theorem Pieces.ajoute_ruban {R : Rencontres V} {W : Submodule (ZMod 2) V} {RW : Rencontres W}
    (hR : ∀ x y : W, RW.croise x y = R.croise x y) {e : V} (he : R.croise e e = 1)
    (hW : ∀ x : W, R.croise e x = 0) (hn : cyclose W + 1 = cyclose V) {c : List W}
    {h : List (W × W)} (p : Pieces RW c h) :
    Pieces R (e :: c.map Subtype.val) (h.map fun a => ((a.1 : V), (a.2 : V))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hR y y).symm.trans (p.ruban y hy)
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (p.rubans.imp ?_)⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact hW y
    · intro x y hxy
      exact (hR x y).symm.trans hxy
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1, h2, h3⟩ := p.anse b hb
    exact ⟨(hR b.1 b.1).symm.trans h1, (hR b.2 b.2).symm.trans h2, (hR b.1 b.2).symm.trans h3⟩
  · refine List.pairwise_map.mpr (p.anses.imp ?_)
    intro a b h1
    exact ⟨(hR a.1 b.1).symm.trans h1.1, (hR a.1 b.2).symm.trans h1.2.1,
      (hR a.2 b.1).symm.trans h1.2.2.1, (hR a.2 b.2).symm.trans h1.2.2.2⟩
  · intro x hx a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hW b.1, hW b.2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2⟩ := p.separes y hy b hb
      exact ⟨(hR y b.1).symm.trans h1, (hR y b.2).symm.trans h2⟩
  · have h1 := p.compte
    simp only [List.length_cons, List.length_map]
    omega

theorem Pieces.ajoute_anse {R : Rencontres V} {W : Submodule (ZMod 2) V} {RW : Rencontres W}
    (hR : ∀ x y : W, RW.croise x y = R.croise x y) {e f : V} (he : R.croise e e = 0)
    (hf : R.croise f f = 0) (hef : R.croise e f = 1)
    (hW : ∀ x : W, R.croise e x = 0 ∧ R.croise f x = 0) (hn : cyclose W + 2 = cyclose V)
    {h : List (W × W)} (p : Pieces RW [] h) :
    Pieces R [] ((e, f) :: h.map fun a => ((a.1 : V), (a.2 : V))) := by
  refine ⟨?_, List.Pairwise.nil, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨he, hf, hef⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨h1, h2, h3⟩ := p.anse b hb
      exact ⟨(hR b.1 b.1).symm.trans h1, (hR b.2 b.2).symm.trans h2,
        (hR b.1 b.2).symm.trans h3⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr (p.anses.imp ?_)⟩
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨(hW b.1).1, (hW b.2).1, (hW b.1).2, (hW b.2).2⟩
    · intro a b h1
      exact ⟨(hR a.1 b.1).symm.trans h1.1, (hR a.1 b.2).symm.trans h1.2.1,
        (hR a.2 b.1).symm.trans h1.2.2.1, (hR a.2 b.2).symm.trans h1.2.2.2⟩
  · intro x hx
    simp at hx
  · have h1 := p.compte
    simp only [List.length_cons, List.length_map, List.length_nil] at h1 ⊢
    omega

/-- Trois rubans valent un ruban et une anse. -/
theorem Pieces.trois_rubans {R : Rencontres V} {x y z : V} {h : List (V × V)}
    (p : Pieces R [x, y, z] h) : Pieces R [x + y + z] ((x + y, y + z) :: h) := by
  have hx : R.croise x x = 1 := p.ruban x (by simp)
  have hy : R.croise y y = 1 := p.ruban y (by simp)
  have hz : R.croise z z = 1 := p.ruban z (by simp)
  have hxy : R.croise x y = 0 := (List.pairwise_cons.mp p.rubans).1 y (by simp)
  have hxz : R.croise x z = 0 := (List.pairwise_cons.mp p.rubans).1 z (by simp)
  have hyz : R.croise y z = 0 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp p.rubans).2).1 z (by simp)
  have hyx : R.croise y x = 0 := (R.reciproque y x).trans hxy
  have hzx : R.croise z x = 0 := (R.reciproque z x).trans hxz
  have hzy : R.croise z y = 0 := (R.reciproque z y).trans hyz
  refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [List.mem_singleton.mp hw]
    simp only [map_add, LinearMap.add_apply, hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy] <;> decide
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [map_add, LinearMap.add_apply, hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy] <;>
        decide
    · exact p.anse a ha
  · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, p.anses⟩
    obtain ⟨h1, h2⟩ := p.separes x (by simp) a ha
    obtain ⟨h3, h4⟩ := p.separes y (by simp) a ha
    obtain ⟨h5, h6⟩ := p.separes z (by simp) a ha
    simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, h5, h6, add_zero, and_self]
  · intro w hw a ha
    rw [List.mem_singleton.mp hw]
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨?_, ?_⟩ <;>
        simp only [map_add, LinearMap.add_apply, hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy] <;>
        decide
    · obtain ⟨h1, h2⟩ := p.separes x (by simp) a ha
      obtain ⟨h3, h4⟩ := p.separes y (by simp) a ha
      obtain ⟨h5, h6⟩ := p.separes z (by simp) a ha
      simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, h5, h6, add_zero, and_self]
  · have h1 := p.compte
    simp only [List.length_cons, List.length_nil] at h1 ⊢
    omega

/-- Et réciproquement. -/
theorem Pieces.ruban_et_anse {R : Rencontres V} {x m t : V} {h : List (V × V)}
    (p : Pieces R [x] ((m, t) :: h)) : Pieces R [x + m, x + t, x + m + t] h := by
  have hx : R.croise x x = 1 := p.ruban x (by simp)
  obtain ⟨hm, ht, hmt⟩ : R.croise m m = 0 ∧ R.croise t t = 0 ∧ R.croise m t = 1 :=
    p.anse (m, t) (by simp)
  obtain ⟨hxm, hxt⟩ : R.croise x m = 0 ∧ R.croise x t = 0 :=
    p.separes x (by simp) (m, t) (by simp)
  have hmx : R.croise m x = 0 := (R.reciproque m x).trans hxm
  have htx : R.croise t x = 0 := (R.reciproque t x).trans hxt
  have htm : R.croise t m = 1 := (R.reciproque t m).trans hmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp only [map_add, LinearMap.add_apply, hx, hm, ht, hmt, hxm, hxt, hmx, htx, htm] <;>
      decide
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        simp only [map_add, LinearMap.add_apply, hx, hm, ht, hmt, hxm, hxt, hmx, htx, htm] <;>
        decide
    · intro w hw
      rw [List.mem_singleton.mp hw]
      simp only [map_add, LinearMap.add_apply, hx, hm, ht, hmt, hxm, hxt, hmx, htx, htm] <;>
        decide
  · exact fun a ha => p.anse a (List.mem_cons_of_mem _ ha)
  · exact (List.pairwise_cons.mp p.anses).2
  · intro w hw a ha
    obtain ⟨h1, h2⟩ := p.separes x (by simp) a (List.mem_cons_of_mem _ ha)
    obtain ⟨h3, h4, h5, h6⟩ : R.croise m a.1 = 0 ∧ R.croise m a.2 = 0 ∧ R.croise t a.1 = 0 ∧
      R.croise t a.2 = 0 := (List.pairwise_cons.mp p.anses).1 a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, h5, h6, add_zero, and_self]
  · have h1 := p.compte
    simp only [List.length_cons, List.length_nil] at h1 ⊢
    omega

/-! ### Les trois familles -/

theorem artiade_en_anses (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (R : Rencontres V), cyclose V = n → Artiade R →
    ∃ h, Pieces R [] h := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ R hn hA
    have hA' : ∀ x, R.croise x x = 0 := hA
    by_cases h0 : ∃ e : V, e ≠ 0
    · obtain ⟨e, he⟩ := h0
      obtain ⟨f, hef⟩ := rencontree R he
      obtain ⟨W, RW, hR, mem, hW⟩ := ote_anse R (hA' e) (hA' f) hef
      obtain ⟨h, p⟩ := ih (cyclose W) (by omega) W RW rfl fun x => (hR x x).trans (hA' x)
      exact ⟨_, p.ajoute_anse hR (hA' e) (hA' f) hef (fun x => (mem x).mp x.2) hW⟩
    · refine ⟨[], ⟨?_, List.Pairwise.nil, ?_, List.Pairwise.nil, ?_, ?_⟩⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
      · have h1 : ∀ x : V, x = 0 := fun x => by_contra fun hx => h0 ⟨x, hx⟩
        have h2 : cyclose V = 0 := finrank_zero_iff_forall_zero.mpr h1
        simp [h2]

theorem perissade_en_pieces (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (R : Rencontres V), cyclose V = n → ¬ Artiade R →
    (∃ x h, Pieces R [x] h) ∨ ∃ x y h, Pieces R [x, y] h := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ R hn hA
    obtain ⟨e, he⟩ := perissade hA
    obtain ⟨W, RW, hR, mem, hW⟩ := ote_ruban R he
    have hW' : ∀ x : W, R.croise e x = 0 := fun x => (mem x).mp x.2
    by_cases hA' : Artiade RW
    · obtain ⟨h, p⟩ := artiade_en_anses _ W RW rfl hA'
      exact Or.inl ⟨e, _, p.ajoute_ruban hR he hW' hW⟩
    · rcases ih (cyclose W) (by omega) W RW rfl hA' with ⟨x, h, p⟩ | ⟨x, y, h, p⟩
      · exact Or.inr ⟨e, x, _, p.ajoute_ruban hR he hW' hW⟩
      · have p' : Pieces R [e, (x : V), (y : V)] _ := p.ajoute_ruban hR he hW' hW
        exact Or.inl ⟨_, _, p'.trois_rubans⟩

/-- Toute surface est faite d'anses seules, ou d'un ruban et d'anses, ou de deux rubans et d'anses.
Dans le premier cas elle est artiad, dans les deux autres elle est perissid. -/
theorem trois_especes [Module.Finite (ZMod 2) V] (R : Rencontres V) :
    (Artiade R ∧ ∃ h, Pieces R [] h) ∨ (∃ x h, Pieces R [x] h) ∨
      ∃ x y h, Pieces R [x, y] h := by
  by_cases hA : Artiade R
  · exact Or.inl ⟨hA, artiade_en_anses _ V R rfl hA⟩
  · exact Or.inr (perissade_en_pieces _ V R rfl hA)

/-! ### L'espace de la perspective -/

/-- Si une ligne c coupe chaque ligne aussi souvent que celle-ci coupe ses voisines, à un nombre
pair près, alors c coupe ses propres voisines autant de fois que le dit la cyclose, à un nombre pair
près. -/
theorem parite_de_la_cyclose (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (R : Rencontres V) (c : V), cyclose V = n →
    (∀ x, R.croise c x = R.croise x x) → R.croise c c = (n : ZMod 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ R c hn hc
    by_cases hA : Artiade R
    · have hA' : ∀ x, R.croise x x = 0 := hA
      obtain ⟨h, p⟩ := artiade_en_anses _ V R rfl hA
      have h1 : n = 2 * h.length := by
        have h2 := p.compte
        simp only [List.length_nil] at h2
        omega
      rw [hA' c, h1, pair_nul]
    · obtain ⟨e, he⟩ := perissade hA
      obtain ⟨W, RW, hR, mem, hW⟩ := ote_ruban R he
      have hce : R.croise c e = 1 := (hc e).trans he
      have hec : R.croise e c = 1 := (R.reciproque e c).trans hce
      have hm : c + e ∈ W := (mem _).mpr (by simp only [map_add, hec, he] <;> decide)
      have h1 := ih (cyclose W) (by omega) W RW ⟨c + e, hm⟩ rfl (by
        intro x
        have h2 : R.croise e x = 0 := (mem x).mp x.2
        rw [hR, hR]
        show R.croise (c + e) x = R.croise x x
        rw [map_add, LinearMap.add_apply, h2, add_zero, hc])
      rw [hR] at h1
      have h3 : R.croise (c + e) (c + e) = R.croise c c + 1 := by
        simp only [map_add, LinearMap.add_apply, hce, hec, he]
        generalize R.croise c c = s
        revert s
        decide
      have h4 : R.croise c c + 1 = ((cyclose W : ℕ) : ZMod 2) := h3.symm.trans h1
      have h5 : n = cyclose W + 1 := by omega
      rw [h5, Nat.cast_add, Nat.cast_one, ← h4]
      generalize R.croise c c = s
      revert s
      decide

/-- Dans l'espace de la perspective, un plan coupe une surface d'ordre impair selon une ligne c.
Deux faits de géométrie sont admis ici. Une ligne x de la surface coupe ses voisines aussi souvent
qu'elle coupe c, à un nombre pair près ; et c coupe ses voisines un nombre impair de fois. Il suit
que la surface est faite d'un ruban et d'anses, et jamais de deux rubans : la liste de Peirce est
complète. -/
theorem dans_la_perspective [Module.Finite (ZMod 2) V] (R : Rencontres V) {c : V}
    (hc : ∀ x, R.croise c x = R.croise x x) (h1 : R.croise c c = 1) :
    ∃ x h, Pieces R [x] h := by
  have h2 : ((cyclose V : ℕ) : ZMod 2) = 1 := (parite_de_la_cyclose _ V R c rfl hc).symm.trans h1
  have pas_pair : ∀ k, cyclose V ≠ 2 * k := by
    intro k hk
    rw [hk, pair_nul] at h2
    exact absurd h2 (by decide)
  rcases trois_especes R with ⟨-, h, p⟩ | h | ⟨x, y, h, p⟩
  · refine absurd (p.compte.trans ?_) (pas_pair h.length)
    simp only [List.length_nil] <;> omega
  · exact h
  · refine absurd (p.compte.trans ?_) (pas_pair (1 + h.length))
    simp only [List.length_cons, List.length_nil] <;> omega

/-- La surface faite de n rubans, et de rien d'autre. -/
def rubans (n : ℕ) : Rencontres (Fin n → ZMod 2) where
  croise := LinearMap.mk₂ (ZMod 2) (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun s x y => by rcases pair_ou_impair s with rfl | rfl <;> simp)
    (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun s x y => by rcases pair_ou_impair s with rfl | rfl <;> simp)
  reciproque := fun x y => by
    simp only [LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  visible := fun x hx => by
    funext i
    have h := hx (Pi.single i 1)
    simpa [Pi.single_apply] using h

/-- La troisième famille n'est pas vide. Deux rubans font la bouteille de Klein : elle n'est ni
artiad, ni faite d'un ruban et d'anses. Hors de l'espace de la perspective, la liste de Peirce est
incomplète. -/
theorem hors_de_la_liste : ¬ Artiade (rubans 2) ∧ ¬ ∃ x h, Pieces (rubans 2) [x] h := by
  constructor
  · intro h
    have h1 : (rubans 2).croise ![1, 0] ![1, 0] = 0 := h _
    have h2 : (rubans 2).croise ![1, 0] ![1, 0] = 1 := by simp [rubans]
    exact absurd (h1.symm.trans h2) (by decide)
  · rintro ⟨x, h, p⟩
    have h1 := p.compte
    have h2 : cyclose (Fin 2 → ZMod 2) = 2 := by simp
    simp only [List.length_cons, List.length_nil] at h1
    omega

/-! ### Le critère de Peirce : une limite, ou aucune -/

/-- Des lignes qui se coupent deux à deux un nombre impair de fois. -/
def Impaires (R : Rencontres V) (l : List V) : Prop := l.Pairwise fun x y => R.croise x y = 1

/-- Sur une surface artiad, il n'y en a jamais plus que la cyclose plus une. -/
theorem limite_artiade [Module.Finite (ZMod 2) V] {R : Rencontres V} (hA : Artiade R) {l : List V}
    (hl : Impaires R l) : l.length ≤ cyclose V + 1 := by
  have hA' : ∀ x, R.croise x x = 0 := hA
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  have hx : ∀ i j : Fin l.length, i ≠ j → R.croise (l.get i) (l.get j) = 1 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact List.pairwise_iff_get.mp hl i j h1
    · exact (R.reciproque _ _).trans (List.pairwise_iff_get.mp hl j i h1)
  let T : (Fin l.length → ZMod 2) →ₗ[ZMod 2] V × ZMod 2 :=
    { toFun := fun a => (∑ i, a i • l.get i, a ⟨0, h0⟩)
      map_add' := fun a a' => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]
      map_smul' := fun s a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply,
          Prod.smul_mk] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha => ?_
    have h1 : ∑ i, a i • l.get i = 0 := congrArg Prod.fst ha
    have h2 : a ⟨0, h0⟩ = 0 := congrArg Prod.snd ha
    have h3 : ∀ j, ∑ i, a i + a j = 0 := by
      intro j
      have h4 : ∀ i, a i * R.croise (l.get i) (l.get j) = a i + if i = j then a j else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij
          rw [hA', mul_zero]
          simp [CharTwo.add_self_eq_zero]
        · rw [hx i j hij, mul_one]
          simp [hij]
      have h5 := congrArg (fun v => R.croise v (l.get j)) h1
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        map_zero, LinearMap.zero_apply, h4, Finset.sum_add_distrib] at h5
      simpa using h5
    funext j
    have h6 := h3 ⟨0, h0⟩
    rw [h2, add_zero] at h6
    have h7 := h3 j
    rwa [h6, zero_add] at h7
  have h8 := LinearMap.finrank_le_finrank_of_injective hT
  simpa using h8

theorem limite_par_les_anses {R : Rencontres V} (hA : Artiade R) : ∀ h : List (V × V),
    (∀ a ∈ h, R.croise a.1 a.2 = 1) →
    (h.Pairwise fun a a' => R.croise a.1 a'.1 = 0 ∧ R.croise a.1 a'.2 = 0 ∧
      R.croise a.2 a'.1 = 0 ∧ R.croise a.2 a'.2 = 0) →
    ∃ (z : V) (l : List V), Impaires R (z :: l) ∧ l.length = 2 * h.length ∧
      ∀ w, (∀ a ∈ h, R.croise w a.1 = 0 ∧ R.croise w a.2 = 0) →
        ∀ x ∈ z :: l, R.croise w x = 0 := by
  have hA' : ∀ x, R.croise x x = 0 := hA
  intro h
  induction h with
  | nil =>
    intro _ _
    refine ⟨0, [], List.pairwise_singleton _ _, rfl, fun w _ x hx => ?_⟩
    rw [List.mem_singleton.mp hx, map_zero]
  | cons a h ih =>
    intro h1 h2
    obtain ⟨e, f⟩ := a
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
    obtain ⟨z, l, hl, hn, hw⟩ := ih (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) h4
    have hef : R.croise e f = 1 := h1 (e, f) (by simp)
    have hfe : R.croise f e = 1 := (R.reciproque f e).trans hef
    have he : ∀ x ∈ z :: l, R.croise e x = 0 :=
      hw e fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1⟩
    have hf : ∀ x ∈ z :: l, R.croise f x = 0 :=
      hw f fun a ha => ⟨(h3 a ha).2.2.1, (h3 a ha).2.2.2⟩
    have hez : R.croise e z = 0 := he z (by simp)
    have hfz : R.croise f z = 0 := hf z (by simp)
    have hze : R.croise z e = 0 := (R.reciproque z e).trans hez
    have hzf : R.croise z f = 0 := (R.reciproque z f).trans hfz
    obtain ⟨hzl, hl'⟩ := List.pairwise_cons.mp hl
    refine ⟨z + e, (z + f) :: (z + e + f) :: l, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
        ⟨?_, hl'⟩⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [map_add, LinearMap.add_apply, hA', hef, hez, hfz, hze, hzf] <;> decide
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [map_add, LinearMap.add_apply, hA', hef, hez, hfz, hze, hzf] <;> decide
        · have h5 : R.croise z x = 1 := hzl x hx
          have h6 := he x (List.mem_cons_of_mem _ hx)
          show R.croise (z + e) x = 1
          rw [map_add, LinearMap.add_apply, h5, h6, add_zero]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [map_add, LinearMap.add_apply, hA', hfe, hez, hfz, hze, hzf] <;> decide
        · have h5 : R.croise z x = 1 := hzl x hx
          have h6 := hf x (List.mem_cons_of_mem _ hx)
          show R.croise (z + f) x = 1
          rw [map_add, LinearMap.add_apply, h5, h6, add_zero]
      · intro x hx
        have h5 : R.croise z x = 1 := hzl x hx
        have h6 := he x (List.mem_cons_of_mem _ hx)
        have h7 := hf x (List.mem_cons_of_mem _ hx)
        show R.croise (z + e + f) x = 1
        simp only [map_add, LinearMap.add_apply, h5, h6, h7, add_zero]
    · simp only [List.length_cons, hn]
      omega
    · intro w h5 x hx
      have h6 := hw w fun a ha => h5 a (List.mem_cons_of_mem _ ha)
      have h7 : R.croise w z = 0 := h6 z (by simp)
      obtain ⟨h8, h9⟩ : R.croise w e = 0 ∧ R.croise w f = 0 := h5 (e, f) (by simp)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [map_add, h7, h8, add_zero]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [map_add, h7, h9, add_zero]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [map_add, h7, h8, h9, add_zero]
      · exact h6 x (List.mem_cons_of_mem _ hx)

/-- Et on en trouve autant : la cyclose plus une. -/
theorem limite_atteinte [Module.Finite (ZMod 2) V] {R : Rencontres V} (hA : Artiade R) :
    ∃ l, Impaires R l ∧ l.length = cyclose V + 1 := by
  obtain ⟨h, p⟩ := artiade_en_anses _ V R rfl hA
  obtain ⟨z, l, hl, hn, -⟩ := limite_par_les_anses hA h (fun a ha => (p.anse a ha).2.2) p.anses
  refine ⟨z :: l, hl, ?_⟩
  have h1 := p.compte
  simp only [List.length_nil] at h1
  simp only [List.length_cons, hn]
  omega

/-- L'exemple de Peirce (NEM 2:178). Sur la surface d'un anneau, trois lignes se coupent deux à deux
un nombre impair de fois, et jamais quatre. -/
theorem trois_jamais_quatre [Module.Finite (ZMod 2) V] {R : Rencontres V} (hA : Artiade R)
    (h2 : cyclose V = 2) :
    (∃ l, Impaires R l ∧ l.length = 3) ∧ ∀ l, Impaires R l → l.length ≤ 3 := by
  refine ⟨?_, fun l hl => ?_⟩
  · obtain ⟨l, hl, h1⟩ := limite_atteinte hA
    exact ⟨l, hl, by omega⟩
  · have h1 := limite_artiade hA hl
    omega

/-- Sur une surface perissid, il n'y a pas de limite : une ligne et ses voisines, autant qu'on
veut. -/
theorem sans_limite {R : Rencontres V} (h : ¬ Artiade R) (n : ℕ) :
    ∃ l, Impaires R l ∧ l.length = n := by
  obtain ⟨x, hx⟩ := perissade h
  refine ⟨List.replicate n x, ?_, by simp⟩
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.replicate_succ]
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih⟩
    rw [List.eq_of_mem_replicate hy]
    exact hx

/-- Le critère de Peirce : « in the case of a perissid surface there is no such limit to the number
of such lines » (NEM 2:178). -/
theorem artiade_ssi_limite [Module.Finite (ZMod 2) V] (R : Rencontres V) :
    Artiade R ↔ ∃ N, ∀ l, Impaires R l → l.length ≤ N := by
  constructor
  · exact fun hA => ⟨_, fun l hl => limite_artiade hA hl⟩
  · rintro ⟨N, hN⟩
    by_contra h
    obtain ⟨l, hl, h1⟩ := sans_limite h (N + 1)
    have h2 := hN l hl
    omega

/-! ### Le théorème 46 -/

/-- Théorème 46 de Peirce (NEM 2:180), sur une surface perissid sans anse, de cyclose un : deux
lignes qui comptent se coupent un nombre impair de fois. -/
theorem theoreme_46 (R : Rencontres V) (h : cyclose V = 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    R.croise x y = 1 := by
  obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one h hx y
  have hs1 : s = 1 := by
    rcases pair_ou_impair s with h0 | h1
    · exact absurd (by rw [← hs, h0, zero_smul]) hy
    · exact h1
  rw [hs1, one_smul] at hs
  subst hs
  by_contra hne
  have h0 : R.croise x x = 0 := (pair_ou_impair _).resolve_right hne
  refine hx (R.visible x fun z => ?_)
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hx z
  rw [map_smul, h0, smul_zero]

/-- La réserve de Peirce, « apart from the effects of fornices », est nécessaire. Avec une anse,
deux lignes dont chacune coupe ses voisines un nombre impair de fois peuvent ne pas se couper. -/
theorem reserve_necessaire {R : Rencontres V} {x m t : V} {h : List (V × V)}
    (p : Pieces R [x] ((m, t) :: h)) :
    ∃ u v, R.croise u u = 1 ∧ R.croise v v = 1 ∧ R.croise u v = 0 := by
  have q := p.ruban_et_anse
  exact ⟨x + m, x + t, q.ruban _ (by simp), q.ruban _ (by simp),
    (List.pairwise_cons.mp q.rubans).1 _ (by simp)⟩

/-! ### Des lignes sans exception -/

/-- Couper la surface le long de u, faire tourner un bord d'un tour, recoller. Une ligne x gagne
alors la ligne u autant de fois qu'elle la coupe. -/
def tordre (R : Rencontres V) (u x : V) : V := x + R.croise x u • u

theorem tordre_garde {R : Rencontres V} (hA : Artiade R) (u x y : V) :
    R.croise (tordre R u x) (tordre R u y) = R.croise x y := by
  have hu : R.croise u u = 0 := hA u
  have huy : R.croise u y = R.croise y u := R.reciproque u y
  simp only [tordre, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu,
    huy]
  generalize R.croise x y = a
  generalize R.croise x u = b
  generalize R.croise y u = c
  revert a b c
  decide

theorem tordre_tordre {R : Rencontres V} (hA : Artiade R) (u x : V) :
    tordre R u (tordre R u x) = x := by
  have hu : R.croise u u = 0 := hA u
  have h1 : R.croise (tordre R u x) u = R.croise x u := by
    simp only [tordre, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hu, smul_zero,
      add_zero]
  show tordre R u x + R.croise (tordre R u x) u • u = x
  rw [h1]
  show x + R.croise x u • u + R.croise x u • u = x
  rw [add_assoc, deux_fois, add_zero]

theorem tordre_vers {R : Rencontres V} (hA : Artiade R) {x y : V} (h : R.croise x y = 1) :
    tordre R (x + y) x = y := by
  have hx : R.croise x x = 0 := hA x
  have h1 : R.croise x (x + y) = 1 := by rw [map_add, hx, h, zero_add]
  show x + R.croise x (x + y) • (x + y) = y
  rw [h1, one_smul, ← add_assoc, deux_fois, zero_add]

/-- Deux lignes qui comptent ont une ligne commune que chacune coupe un nombre impair de fois. -/
theorem temoin_commun (R : Rencontres V) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, R.croise x z = 1 ∧ R.croise y z = 1 := by
  obtain ⟨z, hz⟩ := rencontree R hx
  obtain ⟨w, hw⟩ := rencontree R hy
  rcases pair_ou_impair (R.croise y z) with h1 | h1
  · rcases pair_ou_impair (R.croise x w) with h2 | h2
    · exact ⟨z + w, by rw [map_add, hz, h2, add_zero], by rw [map_add, h1, hw, zero_add]⟩
    · exact ⟨w, h2, hw⟩
  · exact ⟨z, hz, h1⟩

/-- Aucune ligne qui compte n'est d'exception : on peut porter chacune sur chaque autre, sans
changer aucune parité. -/
def SansException (R : Rencontres V) : Prop := ∀ x y : V, x ≠ 0 → y ≠ 0 →
  ∃ f : V → V, Function.Bijective f ∧ (∀ u v, R.croise (f u) (f v) = R.croise u v) ∧ f x = y

/-- Les surfaces sans exception sont les surfaces artiad, et le plan de la perspective. -/
theorem sans_exception_ssi [Module.Finite (ZMod 2) V] (R : Rencontres V) :
    SansException R ↔ Artiade R ∨ cyclose V ≤ 1 := by
  constructor
  · intro h
    by_cases hA : Artiade R
    · exact Or.inl hA
    obtain ⟨e, he⟩ := perissade hA
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    have h1 : ∀ x : V, x ≠ 0 → R.croise x x = 1 := by
      intro x hx
      obtain ⟨f, -, hf, hfx⟩ := h e x he0 hx
      rw [← hfx, hf, he]
    refine Or.inr (finrank_le_one_iff.mpr ⟨e, fun x => ?_⟩)
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, zero_smul]⟩
    refine ⟨1, ?_⟩
    rw [one_smul]
    by_contra hne
    have h2 : e + x ≠ 0 := fun h3 => hne (add_right_cancel (h3.trans (deux_fois x).symm))
    have h5 : R.croise (e + x) (e + x) = 1 := h1 _ h2
    have h6 : R.croise (e + x) (e + x) = 0 := by
      have h7 : R.croise x e = R.croise e x := R.reciproque x e
      simp only [map_add, LinearMap.add_apply, he, h1 x hx, h7]
      generalize R.croise e x = s
      revert s
      decide
    exact absurd (h6.symm.trans h5) (by decide)
  · rintro (hA | h1) x y hx hy
    · obtain ⟨z, h2, h3⟩ := temoin_commun R hx hy
      have h4 : R.croise z y = 1 := (R.reciproque z y).trans h3
      refine ⟨fun w => tordre R (z + y) (tordre R (x + z) w), ?_, fun u v => ?_, ?_⟩
      · have b1 : Function.Bijective (tordre R (z + y)) :=
          Function.Involutive.bijective fun w => tordre_tordre hA (z + y) w
        have b2 : Function.Bijective (tordre R (x + z)) :=
          Function.Involutive.bijective fun w => tordre_tordre hA (x + z) w
        exact b1.comp b2
      · rw [tordre_garde hA, tordre_garde hA]
      · show tordre R (z + y) (tordre R (x + z) x) = y
        rw [tordre_vers hA h2, tordre_vers hA h4]
    · obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
      have h3 : ∀ w : V, w ≠ 0 → w = v := by
        intro w hw
        obtain ⟨s, hs⟩ := hv w
        rcases pair_ou_impair s with h4 | h4
        · exact absurd (by rw [← hs, h4, zero_smul]) hw
        · rw [← hs, h4, one_smul]
      exact ⟨id, Function.bijective_id, fun _ _ => rfl, (h3 x hx).trans (h3 y hy).symm⟩

/-! ### La loi des lignes fermées, au sens des enquêtes E017 et E018 -/

/-- La loi des lignes fermées d'une surface. La relation est « se couper un nombre impair de
fois ». -/
def loi (R : Rencontres V) : Loi (fun _ : Unit => Bool) where
  admet := fun S r => ∃ f : S → V, ∀ x y, r () (paire x y) ↔ R.croise (f x) (f y) = 1
  parties := by
    rintro S T r r' i ⟨f, hf⟩
    refine ⟨f ∘ i.vers, fun x y => ?_⟩
    have h := i.garde () (paire x y)
    rw [paire_vers] at h
    exact h.trans (hf _ _)

/-- Aucune multitude de lignes ne l'épuise. -/
theorem loi_inepuisable (R : Rencontres V) : Inepuisable (loi R) := by
  intro S
  refine ⟨fun _ _ => False, fun _ => 0, fun x y => ⟨False.elim, fun h => ?_⟩⟩
  simp at h

/-- Tant que rien n'est marqué, on ne la coupe pas si et seulement si la surface est artiad. Sur une
surface perissid, il y a deux sortes de lignes : celles qui coupent leurs voisines un nombre impair
de fois, et les autres. -/
theorem loi_indivisible_ssi (R : Rencontres V) {M : Type} [IsEmpty M]
    (rM : Relations (fun _ : Unit => Bool) M) : Indivisible (loi R) rM ↔ Artiade R := by
  have vide : ∀ {S : Type} (r : Relations (fun _ : Unit => Bool) S), Passage rM r := fun r =>
    ⟨fun m => isEmptyElim m, fun m => isEmptyElim m, fun _ v => isEmptyElim (v true)⟩
  refine (indivisible_ssi_semblables (loi R) rM).trans ⟨fun h x => ?_, fun hA => ?_⟩
  · refine (pair_ou_impair _).resolve_right fun hx => ?_
    exact (h Unit Unit (fun _ _ => True) (fun _ _ => False)
      ⟨fun _ => x, fun _ _ => ⟨fun _ => hx, fun _ => trivial⟩⟩
      ⟨fun _ => 0, fun _ _ => ⟨False.elim, fun h2 => by simp at h2⟩⟩
      (vide _) (vide _) () () ()).mp trivial
  · intro S T r r' hS hT _ _ x y k
    obtain ⟨f, hf⟩ := hS
    obtain ⟨g, hg⟩ := hT
    have hA' : ∀ x, R.croise x x = 0 := hA
    rw [paire_soi, paire_soi]
    constructor
    · intro h
      have h1 := (hf x x).mp h
      rw [hA'] at h1
      exact absurd h1 (by decide)
    · intro h
      have h1 := (hg y y).mp h
      rw [hA'] at h1
      exact absurd h1 (by decide)

/-- Elle n'est pas régulière, dès qu'une ligne compte : deux lignes qui se coupent un nombre impair
de fois diffèrent de deux lignes qui ne se coupent pas. -/
theorem loi_irreguliere (R : Rencontres V) {x : V} (hx : x ≠ 0) : ¬ Reguliere (loi R) := by
  intro h
  obtain ⟨y, hy⟩ := rencontree R hx
  let g : Bool → V := fun b => cond b y x
  obtain ⟨f⟩ := h Bool Bool (fun _ v => R.croise (g (v false)) (g (v true)) = 1)
    (fun _ _ => False) ⟨g, fun _ _ => Iff.rfl⟩
    ⟨fun _ => 0, fun _ _ => ⟨False.elim, fun h2 => by simp at h2⟩⟩ inferInstance
    ⟨Equiv.refl _⟩
  exact (f.garde () (paire false true)).mp hy

/-! ### Des liens quelconques -/

/-- N'importe quels liens entre un nombre fini de marques sont ceux de lignes fermées d'une surface.
Si aucune n'est liée à elle-même, la surface est artiad. -/
theorem tout_tableau (L : Type) [Fintype L] [DecidableEq L] (p : L → L → ZMod 2)
    (hp : ∀ i j, p i j = p j i) :
    ∃ (R : Rencontres ((L → ZMod 2) × (L → ZMod 2))) (f : L → (L → ZMod 2) × (L → ZMod 2)),
      (∀ i j, R.croise (f i) (f j) = p i j) ∧ ((∀ i, p i i = 0) → Artiade R) := by
  let b : (L → ZMod 2) × (L → ZMod 2) → (L → ZMod 2) × (L → ZMod 2) → ZMod 2 := fun x y =>
    ∑ i, ∑ j, x.1 i * p i j * y.1 j + ∑ i, x.2 i * y.1 i + ∑ i, x.1 i * y.2 i
  let R : Rencontres ((L → ZMod 2) × (L → ZMod 2)) :=
    { croise := LinearMap.mk₂ (ZMod 2) b
        (fun x x' y => by
          simp only [b, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring)
        (fun s x y => by rcases pair_ou_impair s with rfl | rfl <;> simp [b])
        (fun x y y' => by
          simp only [b, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring)
        (fun s x y => by rcases pair_ou_impair s with rfl | rfl <;> simp [b])
      reciproque := by
        intro x y
        have h1 : ∑ i, ∑ j, x.1 i * p i j * y.1 j = ∑ i, ∑ j, y.1 i * p i j * x.1 j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hp i j]
          ring
        have h2 : ∑ i, x.2 i * y.1 i = ∑ i, y.1 i * x.2 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h3 : ∑ i, x.1 i * y.2 i = ∑ i, y.2 i * x.1 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp only [LinearMap.mk₂_apply, b]
        rw [h1, h2, h3]
        ring
      visible := by
        intro x hx
        have h1 : x.1 = 0 := by
          funext i
          have h := hx (0, Pi.single i 1)
          simpa [b, Pi.single_apply] using h
        have h2 : x.2 = 0 := by
          funext i
          have h := hx (Pi.single i 1, 0)
          simpa [b, Pi.single_apply, h1] using h
        exact Prod.ext h1 h2 }
  refine ⟨R, fun i => (Pi.single i 1, 0), fun i j => ?_, fun h0 x => ?_⟩
  · show b (Pi.single i 1, 0) (Pi.single j 1, 0) = p i j
    simp [b, Pi.single_apply]
  · show ∑ i, ∑ j, x.1 i * p i j * x.1 j + ∑ i, x.2 i * x.1 i + ∑ i, x.1 i * x.2 i = 0
    have h1 : ∑ i, ∑ j, x.1 i * p i j * x.1 j = 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_involution (fun a _ => (a.2, a.1)) ?_ ?_ ?_ ?_
      · intro a _
        have h2 : x.1 a.2 * p a.2 a.1 * x.1 a.1 = x.1 a.1 * p a.1 a.2 * x.1 a.2 := by
          rw [hp a.2 a.1]
          ring
        show x.1 a.1 * p a.1 a.2 * x.1 a.2 + x.1 a.2 * p a.2 a.1 * x.1 a.1 = 0
        rw [h2]
        exact CharTwo.add_self_eq_zero _
      · intro a _ hne heq
        have h2 : a.2 = a.1 := congrArg Prod.fst heq
        apply hne
        rw [h2, h0, mul_zero, zero_mul]
      · intro a _
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · intro a _
        rfl
    have h2 : ∑ i, x.2 i * x.1 i = ∑ i, x.1 i * x.2 i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, zero_add]
    exact CharTwo.add_self_eq_zero _

/-! ### Les définitions du manuscrit 94 -/

/-- Définition 97 de Peirce (NEM 2:283) : sur une surface perissad, on peut tracer autant de lignes
qu'on veut, qui se coupent deux à deux un nombre impair de fois. Tant que la cyclose est finie,
cette définition et celle de 1895 reviennent au même. -/
theorem definition_97 [Module.Finite (ZMod 2) V] (R : Rencontres V) :
    ¬ Artiade R ↔ ∀ n, ∃ l, Impaires R l ∧ l.length = n := by
  refine ⟨fun h n => sans_limite h n, fun h hA => ?_⟩
  obtain ⟨l, hl, h1⟩ := h (cyclose V + 2)
  have h2 := limite_artiade hA hl
  omega

/-- Définition 98 de Peirce (NEM 2:283), prise à la lettre : deux lignes fermées s'y coupent
toujours un nombre pair de fois. Seule la sphère la vérifie, puisque aucune ligne n'y compte. La
surface d'un anneau, que Peirce range pourtant parmi les artiads, ne la vérifie pas. -/
theorem definition_98 (R : Rencontres V) : (∀ x y, R.croise x y = 0) ↔ ∀ x : V, x = 0 := by
  constructor
  · exact fun h x => R.visible x (h x)
  · intro h x y
    rw [h x, map_zero, LinearMap.zero_apply]

/-- Définition 101 de Peirce (NEM 2:284) : on nomme une surface par ses ponts, et par ce qui en
reste une fois les ponts brûlés. La bouteille de Klein a un pont, dont voici le tour m. Toute ligne
qui ne le coupe pas ne compte pour rien, ou est m : le pont brûlé, il ne reste qu'une sphère. Elle
aurait donc le même nom que la surface d'un anneau, alors que la définition 97 en fait une perissad.
-/
theorem pont_de_klein : ∃ m : Fin 2 → ZMod 2, m ≠ 0 ∧ (rubans 2).croise m m = 0 ∧
    ∀ x, (rubans 2).croise m x = 0 → x = 0 ∨ x = m := by
  have key : ∀ x y : Fin 2 → ZMod 2, (rubans 2).croise x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    simp [rubans, Fin.sum_univ_two]
  refine ⟨![1, 1], fun h => ?_, ?_, fun x hx => ?_⟩
  · exact absurd (congrFun h 0) (by decide)
  · rw [key]
    decide
  · rw [key] at hx
    have h1 : ∀ a b : ZMod 2, 1 * a + 1 * b = 0 → b = a := by decide
    have h2 : x 1 = x 0 := h1 _ _ hx
    rcases pair_ou_impair (x 0) with h0 | h0
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨h0, h2.trans h0⟩))
    · exact Or.inr (funext (Fin.forall_fin_two.mpr ⟨h0, h2.trans h0⟩))

/-- Toute ligne se corrige, par un nombre fini de lignes, en une ligne qui ne coupe aucune des anses
données. -/
theorem ecarter {R : Rencontres V} (hA : Artiade R) : ∀ h : List (V × V),
    (∀ a ∈ h, R.croise a.1 a.2 = 1) →
    (h.Pairwise fun a a' => R.croise a.1 a'.1 = 0 ∧ R.croise a.1 a'.2 = 0 ∧
      R.croise a.2 a'.1 = 0 ∧ R.croise a.2 a'.2 = 0) →
    ∃ W : Submodule (ZMod 2) V, W.FG ∧
      (∀ u, (∀ a ∈ h, R.croise u a.1 = 0 ∧ R.croise u a.2 = 0) → ∀ w ∈ W, R.croise u w = 0) ∧
      ∀ x, ∃ w ∈ W, ∀ a ∈ h, R.croise (x + w) a.1 = 0 ∧ R.croise (x + w) a.2 = 0 := by
  have hA' : ∀ x, R.croise x x = 0 := hA
  intro h
  induction h with
  | nil =>
    intro _ _
    refine ⟨⊥, Submodule.fg_bot, fun u _ w hw => ?_, fun x => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    · rw [(Submodule.mem_bot _).mp hw, map_zero]
    · intro a ha
      simp at ha
  | cons a h ih =>
    intro h1 h2
    obtain ⟨e, f⟩ := a
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
    obtain ⟨W, hW, hu, hx⟩ := ih (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) h4
    have hef : R.croise e f = 1 := h1 (e, f) (by simp)
    have hfe : R.croise f e = 1 := (R.reciproque f e).trans hef
    have aux : ∀ u, (∀ a ∈ h, R.croise u a.1 = 0 ∧ R.croise u a.2 = 0) → ∀ a ∈ (e, f) :: h,
        R.croise (u + (R.croise u f • e + R.croise u e • f)) a.1 = 0 ∧
        R.croise (u + (R.croise u f • e + R.croise u e • f)) a.2 = 0 := by
      intro u h5 a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · constructor
        · show R.croise (u + (R.croise u f • e + R.croise u e • f)) e = 0
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hA', hfe,
            smul_eq_mul, mul_zero, mul_one, zero_add]
          exact CharTwo.add_self_eq_zero _
        · show R.croise (u + (R.croise u f • e + R.croise u e • f)) f = 0
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hA', hef,
            smul_eq_mul, mul_zero, mul_one, add_zero]
          exact CharTwo.add_self_eq_zero _
      · obtain ⟨h6, h7⟩ := h5 a ha
        obtain ⟨h8, h9, h10, h11⟩ : R.croise e a.1 = 0 ∧ R.croise e a.2 = 0 ∧
          R.croise f a.1 = 0 ∧ R.croise f a.2 = 0 := h3 a ha
        constructor <;>
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h6, h7, h8, h9,
            h10, h11, smul_zero, add_zero]
    refine ⟨W ⊔ Submodule.span (ZMod 2) {e, f},
      hW.sup (Submodule.fg_span (Set.toFinite _)), ?_, ?_⟩
    · intro u h5 w hw
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hw2
      obtain ⟨h6, h7⟩ : R.croise u e = 0 ∧ R.croise u f = 0 := h5 (e, f) (by simp)
      have h8 := hu u (fun a ha => h5 a (List.mem_cons_of_mem _ ha)) w1 hw1
      simp only [map_add, map_smul, h6, h7, h8, smul_zero, add_zero]
    · intro x
      obtain ⟨w, hw, h5⟩ := hx x
      refine ⟨w + (R.croise (x + w) f • e + R.croise (x + w) e • f),
        Submodule.add_mem_sup hw (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩), fun a ha => ?_⟩
      rw [← add_assoc]
      exact aux (x + w) h5 a ha

/-- Si la cyclose est infinie, on trouve autant d'anses séparées qu'on veut. -/
theorem anses_sans_fin {R : Rencontres V} (hA : Artiade R) (hV : ¬ Module.Finite (ZMod 2) V)
    (n : ℕ) : ∃ h : List (V × V), h.length = n ∧ (∀ a ∈ h, R.croise a.1 a.2 = 1) ∧
      h.Pairwise fun a a' => R.croise a.1 a'.1 = 0 ∧ R.croise a.1 a'.2 = 0 ∧
        R.croise a.2 a'.1 = 0 ∧ R.croise a.2 a'.2 = 0 := by
  induction n with
  | zero =>
    refine ⟨[], rfl, fun a ha => ?_, List.Pairwise.nil⟩
    simp at ha
  | succ n ih =>
    obtain ⟨h, hn, h1, h2⟩ := ih
    obtain ⟨W, hW, hu, hx⟩ := ecarter hA h h1 h2
    obtain ⟨x, hxW⟩ : ∃ x, x ∉ W := by
      by_contra h3
      have h4 : W = ⊤ := Submodule.eq_top_iff'.mpr fun x => by_contra fun h5 => h3 ⟨x, h5⟩
      have h6 : (⊤ : Submodule (ZMod 2) V).FG := by
        rw [← h4]
        exact hW
      exact hV (Module.finite_def.mpr h6)
    obtain ⟨w, hw, hxw⟩ := hx x
    have hne : x + w ≠ 0 := by
      intro h3
      refine hxW ?_
      rw [eq_neg_of_add_eq_zero_left h3]
      exact W.neg_mem hw
    obtain ⟨y, hy⟩ := rencontree R hne
    obtain ⟨w', hw', hyw⟩ := hx y
    have h6 : R.croise (x + w) (y + w') = 1 := by
      rw [map_add, hy, hu (x + w) hxw w' hw', add_zero]
    refine ⟨(x + w, y + w') :: h, by rw [List.length_cons, hn], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h6
      · exact h1 a ha
    · exact List.pairwise_cons.mpr ⟨fun a ha =>
        ⟨(hxw a ha).1, (hxw a ha).2, (hyw a ha).1, (hyw a ha).2⟩, h2⟩

/-- L'éponge de Peirce (NEM 2:285, définition 102), traduite par une cyclose infinie. La limite
était la cyclose plus une : il n'y en a plus. Au sens de la définition 97, la distinction entre
artiad et perissad disparaît donc, comme Peirce le dit. -/
theorem eponge {R : Rencontres V} (hA : Artiade R) (hV : ¬ Module.Finite (ZMod 2) V) (n : ℕ) :
    ∃ l, Impaires R l ∧ l.length = n := by
  obtain ⟨h, hn, h1, h2⟩ := anses_sans_fin hA hV n
  obtain ⟨z, l, hl, hl', -⟩ := limite_par_les_anses hA h h1 h2
  refine ⟨(z :: l).take n, List.Pairwise.sublist (List.take_sublist n (z :: l)) hl, ?_⟩
  rw [List.length_take, List.length_cons]
  omega

/-- Une suite sans fin de lignes, dont chacune ne coupe qu'elle-même. -/
def produit : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun i => Finsupp.lapply i

/-- La ligne numéro i rencontre y autant de fois que y contient cette ligne. -/
theorem produit_ligne (i : ℕ) (y : ℕ →₀ ZMod 2) : produit (Finsupp.single i 1) y = y i := by
  have h : produit (Finsupp.single i 1) = Finsupp.lapply i := by
    unfold produit
    rw [Finsupp.linearCombination_single]
    exact one_smul _ _
  rw [h]
  rfl

theorem produit_symetrique (x y : ℕ →₀ ZMod 2) : produit x y = produit y x := by
  have h : produit = produit.flip := by
    ext i j
    change produit (Finsupp.single i 1) (Finsupp.single j 1) =
      produit (Finsupp.single j 1) (Finsupp.single i 1)
    rw [produit_ligne, produit_ligne]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [Finsupp.single_apply, hij, hij.symm]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem produit_un (x : ℕ →₀ ZMod 2) (i : ℕ) : produit x (Finsupp.single i 1) = x i := by
  rw [produit_symetrique]
  exact produit_ligne i x

/-- La surface qui a une anse pour chaque nombre entier. -/
def sansFin : Rencontres ((ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 2)) where
  croise := LinearMap.mk₂ (ZMod 2) (fun x y => produit x.1 y.2 + produit x.2 y.1)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun s x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun s x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])
  reciproque := fun x y => by
    simp only [LinearMap.mk₂_apply]
    rw [produit_symetrique x.1 y.2, produit_symetrique x.2 y.1]
    exact add_comm _ _
  visible := fun x hx => by
    refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
    · have h := hx (0, Finsupp.single i 1)
      simpa [produit_un] using h
    · have h := hx (Finsupp.single i 1, 0)
      simpa [produit_un] using h

/-- Il existe bien une surface artiad de cyclose infinie. -/
theorem eponge_existe : Artiade sansFin ∧
    ¬ Module.Finite (ZMod 2) ((ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 2)) := by
  constructor
  · intro x
    show produit x.1 x.2 + produit x.2 x.1 = 0
    rw [produit_symetrique x.2 x.1]
    exact CharTwo.add_self_eq_zero _
  · intro h
    have h1 : Module.Finite (ZMod 2) (ℕ →₀ ZMod 2) :=
      Module.Finite.of_surjective (LinearMap.fst (ZMod 2) (ℕ →₀ ZMod 2) (ℕ →₀ ZMod 2))
        Prod.fst_surjective
    have h2 : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ZMod 2))
    exact not_finite ℕ

end

end LignesFermees
