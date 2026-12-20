import Mathlib

namespace Vargas

variable {R : Type*} [LinearOrder R]

def Lt (u v : List R) : Prop :=
  ∃ (p s t : List R) (a b : R), a < b ∧ u = p ++ a :: s ∧ v = p ++ b :: t

def Dans (u v : List R) : Prop := ∃ s : List R, s ≠ [] ∧ u = v ++ s

theorem lt_append_iff (x u v : List R) : Lt (x ++ u) (x ++ v) ↔ Lt u v := by
  constructor
  · intro h
    induction x with
    | nil => simpa using h
    | cons c x ih =>
      obtain ⟨p, s, t, a, b, hab, hu, hv⟩ := h
      cases p with
      | nil =>
        simp at hu hv
        exact absurd (hu.1.symm.trans hv.1) (ne_of_lt hab)
      | cons d p =>
        simp at hu hv
        exact ih ⟨p, s, t, a, b, hab, hu.2, hv.2⟩
  · rintro ⟨p, s, t, a, b, hab, rfl, rfl⟩
    exact ⟨x ++ p, s, t, a, b, hab, by simp, by simp⟩

theorem dans_append_iff (x u v : List R) : Dans (x ++ u) (x ++ v) ↔ Dans u v := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rw [List.append_assoc] at h; exact List.append_cancel_left h⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by simp⟩

theorem not_lt_nil_left (v : List R) : ¬ Lt [] v := by
  rintro ⟨p, s, t, a, b, -, h, -⟩
  simp at h

theorem not_lt_nil_right (u : List R) : ¬ Lt u [] := by
  rintro ⟨p, s, t, a, b, -, -, h⟩
  simp at h

theorem lt_cons_cons (a b : R) (u v : List R) :
    Lt (a :: u) (b :: v) ↔ a < b ∨ (a = b ∧ Lt u v) := by
  constructor
  · rintro ⟨p, s, t, a', b', hab, hu, hv⟩
    cases p with
    | nil =>
      simp at hu hv
      left
      rw [hu.1, hv.1]
      exact hab
    | cons c p =>
      simp at hu hv
      right
      exact ⟨hu.1.trans hv.1.symm, p, s, t, a', b', hab, hu.2, hv.2⟩
  · rintro (hab | ⟨rfl, p, s, t, a', b', hab, rfl, rfl⟩)
    · exact ⟨[], u, v, a, b, hab, rfl, rfl⟩
    · exact ⟨a :: p, s, t, a', b', hab, rfl, rfl⟩

theorem lt_irrefl' (u : List R) : ¬ Lt u u := by
  induction u with
  | nil => exact not_lt_nil_left _
  | cons a u ih =>
    rw [lt_cons_cons]
    rintro (h | ⟨-, h⟩)
    · exact lt_irrefl a h
    · exact ih h

theorem lt_trans' {u v w : List R} (h1 : Lt u v) (h2 : Lt v w) : Lt u w := by
  induction u generalizing v w with
  | nil => exact absurd h1 (not_lt_nil_left _)
  | cons a u ih =>
    cases v with
    | nil => exact absurd h1 (not_lt_nil_right _)
    | cons b v =>
      cases w with
      | nil => exact absurd h2 (not_lt_nil_right _)
      | cons c w =>
        rw [lt_cons_cons] at h1 h2 ⊢
        rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, ih h1 h2⟩

abbrev Lieu (R : Type*) := {u : List R // u ≠ []}

def Monade (x : Lieu R) := {y : Lieu R // Dans y.1 x.1}

def reflet (x : Lieu R) : Monade x ≃ Lieu R where
  toFun y := ⟨y.1.1.drop x.1.length, by
    obtain ⟨s, hs, h⟩ := y.2
    rw [h, List.drop_left]
    exact hs⟩
  invFun z := ⟨⟨x.1 ++ z.1, fun h => x.2 (List.append_eq_nil_iff.mp h).1⟩, ⟨z.1, z.2, rfl⟩⟩
  left_inv y := by
    obtain ⟨⟨u, hu⟩, s, hs, h⟩ := y
    have h' : u = x.1 ++ s := h
    apply Subtype.ext
    apply Subtype.ext
    show x.1 ++ u.drop x.1.length = u
    rw [h', List.drop_left]
  right_inv z := by
    apply Subtype.ext
    simp

theorem monade_eq (x : Lieu R) (y : Monade x) : y.1.1 = x.1 ++ (reflet x y).1 := by
  obtain ⟨s, hs, h⟩ := y.2
  show y.1.1 = x.1 ++ y.1.1.drop x.1.length
  rw [h, List.drop_left]

theorem reflexivite (x : Lieu R) (y z : Monade x) :
    (Lt y.1.1 z.1.1 ↔ Lt (reflet x y).1 (reflet x z).1) ∧
    (Dans y.1.1 z.1.1 ↔ Dans (reflet x y).1 (reflet x z).1) := by
  have h1 := lt_append_iff x.1 (reflet x y).1 (reflet x z).1
  have h2 := dans_append_iff x.1 (reflet x y).1 (reflet x z).1
  rw [← monade_eq, ← monade_eq] at h1 h2
  exact ⟨h1, h2⟩

theorem homogeneite (x y : Lieu R) :
    ∃ f : Monade x ≃ Monade y, ∀ a b : Monade x,
      (Lt a.1.1 b.1.1 ↔ Lt (f a).1.1 (f b).1.1) ∧
      (Dans a.1.1 b.1.1 ↔ Dans (f a).1.1 (f b).1.1) := by
  refine ⟨(reflet x).trans (reflet y).symm, fun a b => ?_⟩
  have h1 := reflexivite x a b
  have h2 := reflexivite y ((reflet y).symm (reflet x a)) ((reflet y).symm (reflet x b))
  simp only [Equiv.apply_symm_apply] at h2
  simp only [Equiv.trans_apply]
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem toute_partie_a_des_parties [Inhabited R] (x : Lieu R) :
    ∃ y : Lieu R, Dans y.1 x.1 :=
  ⟨⟨x.1 ++ [default], by simp⟩, [default], by simp, rfl⟩

theorem lieux_emboites_incomparables [Inhabited R] :
    ∃ x y : Lieu R, Dans y.1 x.1 ∧ ¬ Lt x.1 y.1 ∧ ¬ Lt y.1 x.1 := by
  refine ⟨⟨[default], by simp⟩, ⟨[default, default], by simp⟩, ⟨[default], by simp, rfl⟩, ?_, ?_⟩
  · intro h
    rw [lt_cons_cons] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact not_lt_nil_left _ h
  · intro h
    rw [lt_cons_cons] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact not_lt_nil_right _ h

end Vargas

theorem echelle_de_peirce_depassee (n : ℕ) :
    Cardinal.beth n < Cardinal.beth Ordinal.omega0 :=
  Cardinal.beth_strictMono (by
    first
    | exact Ordinal.natCast_lt_omega0 n
    | exact Ordinal.nat_lt_omega0 n
    | exact Ordinal.lt_omega0.2 ⟨n, rfl⟩
    | simp)
