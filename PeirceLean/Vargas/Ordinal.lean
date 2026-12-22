/-
  Le modèle de Vargas pour le continu de Peirce, aux longueurs ordinales. Enquête E007.

  F. Vargas (dans Zalamea éd., Advances in Peircean Mathematics, 2022, p. 44-45) :
  « For α ∈ Ord ∖ {0} let ⟨𝒞α, <α⟩ be defined as the set of α-real sequences with the
  lexicographical order. » Théorème 2.1 : chaque monade est isomorphe au tout.
  https://rayons.kenoseme.fr/lire/Zalamea2022Advances?page=45&passage=The%20isomorphism%20follows%20because%20any%20sequence%20of%20ordinals%20cofinal%20in%20Ord%20is%20order-isomorphic%20to%20this%20class

  Ici, R est un ordre linéaire quelconque (ℝ chez Vargas). Les longueurs sont des ordinaux de
  l'univers des ensembles ; les lieux forment donc un type de l'univers supérieur, ce qui joue
  le rôle de la « classe propre » de Vargas (théorème `supermultitude`).
  Résultats : théorème 2.1 (`reflexivite`), corollaire 2.1 (`homogeneite`), version bornée
  pour une borne close par addition (`reflexivite_bornee`), échec pour une borne successeur
  (`non_reflexif_successeur`).
-/
import Mathlib

namespace VargasOrdinal

noncomputable section

/-! Outils sur les ordinaux, écrits de façon à résister aux renommages de Mathlib. -/

theorem le_add_droite (a b : Ordinal.{0}) : a ≤ a + b := by
  first
  | exact Ordinal.le_add_right a b
  | exact le_self_add
  | simp

theorem add_le_iff (a b c : Ordinal.{0}) : a + b ≤ a + c ↔ b ≤ c := by
  first
  | exact Ordinal.add_le_add_iff_left a
  | exact add_le_add_iff_left a

theorem add_lt_iff (a b c : Ordinal.{0}) : a + b < a + c ↔ b < c := by
  first
  | exact Ordinal.add_lt_add_iff_left a
  | exact add_lt_add_iff_left a

theorem add_sub_le (a b : Ordinal.{0}) (h : a ≤ b) : a + (b - a) = b := by
  first
  | exact Ordinal.add_sub_cancel_of_le h
  | exact add_tsub_cancel_of_le h

theorem add_sub_gauche (a b : Ordinal.{0}) : a + b - a = b := by
  first
  | exact Ordinal.add_sub_cancel a b
  | exact add_tsub_cancel_left a b
  | simp

theorem sub_le_soi (a b : Ordinal.{0}) : a - b ≤ a := by
  first
  | exact Ordinal.sub_le_self a b
  | exact tsub_le_self
  | simp

variable {R : Type} [LinearOrder R] [Inhabited R]

/-- Un lieu de Vargas : une suite d'éléments de R, de longueur ordinale non nulle.
Au-delà de sa longueur, la suite vaut `default` (pour que l'égalité soit l'égalité). -/
structure Lieu (R : Type) [Inhabited R] : Type 1 where
  len : Ordinal.{0}
  val : Ordinal.{0} → R
  len_pos : 0 < len
  val_eq : ∀ γ, len ≤ γ → val γ = default

namespace Lieu

theorem ext' {a b : Lieu R} (hl : a.len = b.len) (hv : ∀ γ < a.len, a.val γ = b.val γ) :
    a = b := by
  obtain ⟨la, va, pa, ea⟩ := a
  obtain ⟨lb, vb, pb, eb⟩ := b
  change la = lb at hl
  change ∀ γ < la, va γ = vb γ at hv
  subst hl
  have : va = vb := by
    funext γ
    by_cases h : γ < la
    · exact hv γ h
    · rw [ea γ (not_lt.mp h), eb γ (not_lt.mp h)]
  subst this
  rfl

/-- La suite constante de longueur μ. -/
def const (μ : Ordinal.{0}) (h : 0 < μ) : Lieu R where
  len := μ
  val _ := default
  len_pos := h
  val_eq _ _ := rfl

end Lieu

open Lieu

/-- L'ordre de Vargas : comparaison lexicographique jusqu'à la plus courte longueur. -/
def Lt (x y : Lieu R) : Prop :=
  ∃ γ, γ < x.len ∧ γ < y.len ∧ (∀ δ < γ, x.val δ = y.val δ) ∧ x.val γ < y.val γ

/-- `Dans y x` : y prolonge strictement x (la relation E de Vargas). -/
def Dans (y x : Lieu R) : Prop :=
  x.len < y.len ∧ ∀ δ < x.len, y.val δ = x.val δ

/-- La concaténation x ⌢ z. -/
def concat (x z : Lieu R) : Lieu R where
  len := x.len + z.len
  val γ := if γ < x.len then x.val γ else z.val (γ - x.len)
  len_pos := lt_of_lt_of_le x.len_pos (le_add_droite _ _)
  val_eq γ h := by
    have h1 : x.len ≤ γ := le_trans (le_add_droite _ _) h
    show (if γ < x.len then x.val γ else z.val (γ - x.len)) = default
    rw [if_neg (not_lt.mpr h1)]
    apply z.val_eq
    rw [← add_sub_le _ _ h1] at h
    exact (add_le_iff _ _ _).mp h

theorem concat_len (x z : Lieu R) : (concat x z).len = x.len + z.len := rfl

theorem concat_val_lt {x z : Lieu R} {γ : Ordinal.{0}} (h : γ < x.len) :
    (concat x z).val γ = x.val γ := if_pos h

theorem concat_val_add (x z : Lieu R) (δ : Ordinal.{0}) :
    (concat x z).val (x.len + δ) = z.val δ := by
  show (if x.len + δ < x.len then x.val (x.len + δ) else z.val (x.len + δ - x.len)) = z.val δ
  rw [if_neg (not_lt.mpr (le_add_droite _ _)), add_sub_gauche]

/-- Ce qui reste de y une fois retiré son début x. -/
def reste (x y : Lieu R) (h : x.len < y.len) : Lieu R where
  len := y.len - x.len
  val δ := y.val (x.len + δ)
  len_pos := by
    by_contra h0
    have h0' : y.len - x.len = 0 := by
      first
      | exact Ordinal.le_zero.mp (not_lt.mp h0)
      | exact le_antisymm (not_lt.mp h0) (Ordinal.zero_le _)
      | exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have h2 := add_sub_le x.len y.len h.le
    rw [h0', add_zero] at h2
    exact absurd h2 (ne_of_lt h)
  val_eq δ hδ := by
    apply y.val_eq
    rw [← add_sub_le x.len y.len h.le]
    exact (add_le_iff _ _ _).mpr hδ

theorem decompose {x : Lieu R} {δ : Ordinal.{0}} (h : ¬ δ < x.len) :
    ∃ δ', δ = x.len + δ' :=
  ⟨δ - x.len, (add_sub_le _ _ (not_lt.mp h)).symm⟩

theorem lt_concat_iff (x u v : Lieu R) : Lt (concat x u) (concat x v) ↔ Lt u v := by
  constructor
  · rintro ⟨γ, hγu, hγv, hagree, hlt⟩
    rw [concat_len] at hγu hγv
    by_cases hγ : γ < x.len
    · rw [concat_val_lt hγ, concat_val_lt hγ] at hlt
      exact absurd hlt (lt_irrefl _)
    · obtain ⟨γ', rfl⟩ := decompose hγ
      refine ⟨γ', (add_lt_iff _ _ _).mp hγu, (add_lt_iff _ _ _).mp hγv, ?_, ?_⟩
      · intro δ hδ
        have h := hagree (x.len + δ) ((add_lt_iff _ _ _).mpr hδ)
        rwa [concat_val_add, concat_val_add] at h
      · rwa [concat_val_add, concat_val_add] at hlt
  · rintro ⟨γ, hγu, hγv, hagree, hlt⟩
    refine ⟨x.len + γ, ?_, ?_, ?_, ?_⟩
    · rw [concat_len]; exact (add_lt_iff _ _ _).mpr hγu
    · rw [concat_len]; exact (add_lt_iff _ _ _).mpr hγv
    · intro δ hδ
      by_cases h : δ < x.len
      · rw [concat_val_lt h, concat_val_lt h]
      · obtain ⟨δ', rfl⟩ := decompose h
        rw [concat_val_add, concat_val_add]
        exact hagree δ' ((add_lt_iff _ _ _).mp hδ)
    · rw [concat_val_add, concat_val_add]; exact hlt

theorem dans_concat_iff (x u v : Lieu R) : Dans (concat x u) (concat x v) ↔ Dans u v := by
  constructor
  · rintro ⟨hlen, hval⟩
    rw [concat_len, concat_len] at hlen
    refine ⟨(add_lt_iff _ _ _).mp hlen, fun δ hδ => ?_⟩
    have h := hval (x.len + δ) (by rw [concat_len]; exact (add_lt_iff _ _ _).mpr hδ)
    rwa [concat_val_add, concat_val_add] at h
  · rintro ⟨hlen, hval⟩
    refine ⟨by rw [concat_len, concat_len]; exact (add_lt_iff _ _ _).mpr hlen, fun δ hδ => ?_⟩
    rw [concat_len] at hδ
    by_cases h : δ < x.len
    · rw [concat_val_lt h, concat_val_lt h]
    · obtain ⟨δ', rfl⟩ := decompose h
      rw [concat_val_add, concat_val_add]
      exact hval δ' ((add_lt_iff _ _ _).mp hδ)

theorem concat_dans (x z : Lieu R) : Dans (concat x z) x := by
  refine ⟨?_, fun δ hδ => concat_val_lt hδ⟩
  rw [concat_len]
  have h := (add_lt_iff x.len 0 z.len).mpr z.len_pos
  rwa [add_zero] at h

theorem concat_reste (x y : Lieu R) (h : Dans y x) : concat x (reste x y h.1) = y := by
  apply Lieu.ext'
  · exact add_sub_le _ _ h.1.le
  · intro γ _
    by_cases hγ : γ < x.len
    · rw [concat_val_lt hγ]; exact (h.2 γ hγ).symm
    · obtain ⟨γ', rfl⟩ := decompose hγ
      rw [concat_val_add]
      rfl

theorem reste_concat (x z : Lieu R) : reste x (concat x z) (concat_dans x z).1 = z := by
  apply Lieu.ext'
  · exact add_sub_gauche _ _
  · intro δ _
    exact concat_val_add x z δ

/-- La monade de x : les lieux qui sont dans x. -/
def Monade (x : Lieu R) := {y : Lieu R // Dans y x}

/-- Le reflet : la monade de x est en bijection avec le tout. -/
def reflet (x : Lieu R) : Monade x ≃ Lieu R where
  toFun y := reste x y.1 y.2.1
  invFun z := ⟨concat x z, concat_dans x z⟩
  left_inv y := Subtype.ext (concat_reste x y.1 y.2)
  right_inv z := reste_concat x z

/-- Théorème 2.1 de Vargas : chaque monade est isomorphe au tout, pour l'ordre et pour E. -/
theorem reflexivite (x : Lieu R) (a b : Monade x) :
    (Lt a.1 b.1 ↔ Lt (reflet x a) (reflet x b)) ∧
    (Dans a.1 b.1 ↔ Dans (reflet x a) (reflet x b)) := by
  have ha : concat x (reflet x a) = a.1 := concat_reste x a.1 a.2
  have hb : concat x (reflet x b) = b.1 := concat_reste x b.1 b.2
  have h1 := lt_concat_iff x (reflet x a) (reflet x b)
  have h2 := dans_concat_iff x (reflet x a) (reflet x b)
  rw [ha, hb] at h1 h2
  exact ⟨h1, h2⟩

/-- Corollaire 2.1 : deux monades quelconques sont isomorphes. -/
theorem homogeneite (x y : Lieu R) :
    ∃ f : Monade x ≃ Monade y, ∀ a b : Monade x,
      (Lt a.1 b.1 ↔ Lt (f a).1 (f b).1) ∧ (Dans a.1 b.1 ↔ Dans (f a).1 (f b).1) := by
  refine ⟨(reflet x).trans (reflet y).symm, fun a b => ?_⟩
  have h1 := reflexivite x a b
  have h2 := reflexivite y ((reflet y).symm (reflet x a)) ((reflet y).symm (reflet x b))
  simp only [Equiv.apply_symm_apply] at h2
  simp only [Equiv.trans_apply]
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Supermultitude : les lieux ne forment pas un ensemble (ils ne tiennent dans aucun type
de l'univers des ensembles `Type`). -/
theorem supermultitude : ¬ Small.{0} (Lieu R) := by
  intro hs
  let f : Ordinal.{0} → Lieu R := fun α => Lieu.const (α + 1) (by
    first
    | exact Ordinal.add_one_pos α
    | exact lt_of_lt_of_le zero_lt_one (by simp)
    | simp)
  have hf : Function.Injective f := by
    intro α β h
    have h' : α + 1 = β + 1 := congrArg Lieu.len h
    first
    | exact Order.succ_injective (by rwa [Ordinal.add_one_eq_succ, Ordinal.add_one_eq_succ] at h')
    | exact Order.succ_injective (by simpa [Order.succ_eq_add_one] using h')
    | simpa using h'
  have : Small.{0} Ordinal.{0} := small_of_injective hf
  first
  | exact not_small_ordinal.{0, 0} this
  | exact Ordinal.not_small_ordinal this

/-! Le modèle borné 𝒞_{<b} : les lieux de longueur < b. -/

def C (b : Ordinal.{0}) := {y : Lieu R // y.len < b}

def MonadeB (b : Ordinal.{0}) (x : Lieu R) := {y : Lieu R // y.len < b ∧ Dans y x}

/-- Si b est additivement indécomposable (hypothèse `hb` : b est clos par addition), la monade de x dans 𝒞_{<b} est en bijection
avec 𝒞_{<b}. -/
def refletB (b : Ordinal.{0}) (hb : ∀ a c : Ordinal.{0}, a < b → c < b → a + c < b) (x : Lieu R)
    (hx : x.len < b) : MonadeB b x ≃ C (R := R) b where
  toFun y := ⟨reste x y.1 y.2.2.1, lt_of_le_of_lt (sub_le_soi _ _) y.2.1⟩
  invFun z := ⟨concat x z.1, by rw [concat_len]; exact hb _ _ hx z.2, concat_dans x z.1⟩
  left_inv y := Subtype.ext (concat_reste x y.1 y.2.2)
  right_inv z := Subtype.ext (reste_concat x z.1)

theorem reflexivite_bornee (b : Ordinal.{0}) (hb : ∀ a c : Ordinal.{0}, a < b → c < b → a + c < b) (x : Lieu R)
    (hx : x.len < b) (a c : MonadeB b x) :
    (Lt a.1 c.1 ↔ Lt (refletB b hb x hx a).1 (refletB b hb x hx c).1) ∧
    (Dans a.1 c.1 ↔ Dans (refletB b hb x hx a).1 (refletB b hb x hx c).1) := by
  have ha : concat x (refletB b hb x hx a).1 = a.1 := concat_reste x a.1 a.2.2
  have hc : concat x (refletB b hb x hx c).1 = c.1 := concat_reste x c.1 c.2.2
  have h1 := lt_concat_iff x (refletB b hb x hx a).1 (refletB b hb x hx c).1
  have h2 := dans_concat_iff x (refletB b hb x hx a).1 (refletB b hb x hx c).1
  rw [ha, hc] at h1 h2
  exact ⟨h1, h2⟩

/-- Réciproque, cas d'une borne successeur : dans 𝒞_{<μ+1}, un lieu de longueur μ a une
monade vide, alors que le tout n'est pas vide. -/
theorem non_reflexif_successeur (μ : Ordinal.{0}) (hμ : 0 < μ) :
    ∃ x : Lieu R, x.len < Order.succ μ ∧ IsEmpty (MonadeB (Order.succ μ) x) ∧
      Nonempty (C (R := R) (Order.succ μ)) := by
  refine ⟨Lieu.const μ hμ, Order.lt_succ μ, ⟨fun y => ?_⟩, ⟨⟨Lieu.const μ hμ, Order.lt_succ μ⟩⟩⟩
  have h1 : y.1.len ≤ μ := Order.lt_succ_iff.mp y.2.1
  have h2 : μ < y.1.len := y.2.2.1
  exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)

end

end VargasOrdinal
