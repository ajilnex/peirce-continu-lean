import PeirceLean.Vargas.Ordinal

/-!
  Le modèle de Vargas borné : quand est-il réflexif ? Enquête E007.
-/

namespace VargasOrdinal

noncomputable section

variable {R : Type} [LinearOrder R] [Inhabited R]

/-- Le début de longueur β d'un lieu y. -/
def debut (y : Lieu R) (β : Ordinal.{0}) (h0 : 0 < β) : Lieu R where
  len := β
  val γ := if γ < β then y.val γ else default
  len_pos := h0
  val_eq γ h := by simp [not_lt.mpr h]

theorem dans_debut (y : Lieu R) {β : Ordinal.{0}} (h0 : 0 < β) (hβ : β < y.len) :
    Dans y (debut y β h0) := by
  refine ⟨hβ, fun δ hδ => ?_⟩
  have hδ' : δ < β := hδ
  show y.val δ = if δ < β then y.val δ else default
  simp [hδ']

/-- Un isomorphisme pour la seule relation « dans » conserve les longueurs : la profondeur
d'un lieu se lit dans la suite des lieux qui le contiennent. -/
theorem longueur_conservee {c b : Ordinal.{0}} (φ : C (R := R) c ≃ C (R := R) b)
    (hφ : ∀ y z : C (R := R) c, Dans y.1 z.1 ↔ Dans (φ y).1 (φ z).1) :
    ∀ (o : Ordinal.{0}) (y : C (R := R) c), y.1.len = o → (φ y).1.len = o := by
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro y hy
    rcases lt_trichotomy (φ y).1.len o with h | h | h
    · have hlt : (φ y).1.len < y.1.len := by rw [hy]; exact h
      let z : C (R := R) c := ⟨debut y.1 (φ y).1.len (φ y).1.len_pos, hlt.trans y.2⟩
      have hz : Dans y.1 z.1 := dans_debut y.1 _ hlt
      have h1 : (φ z).1.len = (φ y).1.len := ih _ h z rfl
      have h2 : (φ z).1.len < (φ y).1.len := ((hφ y z).mp hz).1
      exact absurd h2 (not_lt.mpr h1.ge)
    · exact h
    · have h0 : 0 < o := by rw [← hy]; exact y.1.len_pos
      let w : C (R := R) b := ⟨debut (φ y).1 o h0, h.trans (φ y).2⟩
      have hw : Dans (φ y).1 w.1 := dans_debut _ _ h
      have hz : Dans y.1 (φ.symm w).1 := by
        rw [hφ, Equiv.apply_symm_apply]
        exact hw
      have h1 : (φ.symm w).1.len < o := by rw [← hy]; exact hz.1
      have h2 : (φ (φ.symm w)).1.len = (φ.symm w).1.len := ih _ h1 (φ.symm w) rfl
      rw [Equiv.apply_symm_apply] at h2
      have h3 : o = (φ.symm w).1.len := h2
      exact absurd h1 (not_lt.mpr h3.le)

/-- Sans aucune hypothèse sur la borne : la monade de x dans 𝒞_{<b} est le modèle borné par
ce qui reste de b une fois retirée la longueur de x. -/
def refletG (b : Ordinal.{0}) (x : Lieu R) (hx : x.len < b) :
    MonadeB b x ≃ C (R := R) (b - x.len) where
  toFun y := ⟨reste x y.1 y.2.2.1, by
    rw [← add_lt_iff x.len, add_sub_le _ _ hx.le]
    show x.len + (y.1.len - x.len) < b
    rw [add_sub_le _ _ y.2.2.1.le]
    exact y.2.1⟩
  invFun z := ⟨concat x z.1, by
    rw [concat_len]
    have h := (add_lt_iff x.len _ _).mpr z.2
    rwa [add_sub_le _ _ hx.le] at h, concat_dans x z.1⟩
  left_inv y := Subtype.ext (concat_reste x y.1 y.2.2)
  right_inv z := Subtype.ext (reste_concat x z.1)

theorem refletG_iso (b : Ordinal.{0}) (x : Lieu R) (hx : x.len < b) (y z : MonadeB b x) :
    (Lt y.1 z.1 ↔ Lt (refletG b x hx y).1 (refletG b x hx z).1) ∧
    (Dans y.1 z.1 ↔ Dans (refletG b x hx y).1 (refletG b x hx z).1) := by
  have hy : concat x (refletG b x hx y).1 = y.1 := concat_reste x y.1 y.2.2
  have hz : concat x (refletG b x hx z).1 = z.1 := concat_reste x z.1 z.2.2
  have h1 := lt_concat_iff x (refletG b x hx y).1 (refletG b x hx z).1
  have h2 := dans_concat_iff x (refletG b x hx y).1 (refletG b x hx z).1
  rw [hy, hz] at h1 h2
  exact ⟨h1, h2⟩

/-- Le modèle borné par b est réflexif : chaque monade y est isomorphe au tout. -/
def Reflexif (R : Type) [LinearOrder R] [Inhabited R] (b : Ordinal.{0}) : Prop :=
  ∀ x : Lieu R, x.len < b → ∃ φ : MonadeB b x ≃ C (R := R) b, ∀ y z : MonadeB b x,
    (Lt y.1 z.1 ↔ Lt (φ y).1 (φ z).1) ∧ (Dans y.1 z.1 ↔ Dans (φ y).1 (φ z).1)

/-- Le modèle de Vargas borné par b est réflexif si et seulement si b est clos par addition. -/
theorem reflexif_ssi_clos (b : Ordinal.{0}) :
    Reflexif R b ↔ ∀ a c : Ordinal.{0}, a < b → c < b → a + c < b := by
  constructor
  · intro h a c ha hc
    by_contra hlt
    have hle : b ≤ a + c := not_lt.mp hlt
    have ha0 : 0 < a := by
      by_contra h0
      have h0' : a = 0 := by
        first
        | exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
        | exact Ordinal.le_zero.mp (not_lt.mp h0)
      rw [h0', zero_add] at hle
      exact absurd hc (not_lt.mpr hle)
    have hx : (Lieu.const (R := R) a ha0).len < b := ha
    obtain ⟨φ, hφ⟩ := h (Lieu.const a ha0) hx
    let g := refletG b (Lieu.const (R := R) a ha0) hx
    let ψ := g.symm.trans φ
    have hψ : ∀ y z : C (R := R) (b - a), Dans y.1 z.1 ↔ Dans (ψ y).1 (ψ z).1 := by
      intro y z
      have h1 := (refletG_iso b (Lieu.const (R := R) a ha0) hx (g.symm y) (g.symm z)).2
      have hy : refletG b (Lieu.const (R := R) a ha0) hx (g.symm y) = y := g.apply_symm_apply y
      have hz : refletG b (Lieu.const (R := R) a ha0) hx (g.symm z) = z := g.apply_symm_apply z
      rw [hy, hz] at h1
      exact h1.symm.trans (hφ _ _).2
    have hab : a + (b - a) = b := add_sub_le a b ha.le
    have hd : 0 < b - a := by
      rw [← add_lt_iff a, add_zero, hab]
      exact ha
    have hdc : b - a ≤ c := by
      rw [← add_le_iff a, hab]
      exact hle
    let w : C (R := R) b := ⟨Lieu.const (b - a) hd, lt_of_le_of_lt hdc hc⟩
    have h2 : (ψ (ψ.symm w)).1.len = (ψ.symm w).1.len :=
      longueur_conservee ψ hψ _ (ψ.symm w) rfl
    rw [Equiv.apply_symm_apply] at h2
    have h3 : (ψ.symm w).1.len < b - a := (ψ.symm w).2
    have h4 : b - a = (ψ.symm w).1.len := h2
    exact absurd h3 (not_lt.mpr h4.le)
  · intro hb x hx
    exact ⟨refletB b hb x hx, reflexivite_bornee b hb x hx⟩

/-- Forme explicite : les bornes réflexives sont 0 et les puissances de ω. -/
theorem reflexif_ssi_puissance (b : Ordinal.{0}) :
    Reflexif R b ↔ b = 0 ∨ ∃ e : Ordinal.{0}, Ordinal.omega0 ^ e = b := by
  rw [reflexif_ssi_clos]
  have h := Ordinal.isPrincipal_add_iff_zero_or_omega0_opow (o := b)
  constructor
  · intro hb
    exact h.mp (fun x y hx hy => hb x y hx hy)
  · intro hb a c ha hc
    exact h.mpr hb ha hc

/-- Exemple : le modèle borné par ω + ω n'est pas réflexif. -/
theorem non_reflexif_omega_deux :
    ¬ Reflexif R (Ordinal.omega0 + Ordinal.omega0) := by
  rw [reflexif_ssi_clos]
  intro h
  have h1 : Ordinal.omega0.{0} < Ordinal.omega0 + Ordinal.omega0 := by
    have h2 := (add_lt_iff Ordinal.omega0 0 Ordinal.omega0).mpr Ordinal.omega0_pos
    rwa [add_zero] at h2
  exact lt_irrefl _ (h _ _ h1 h1)

end

end VargasOrdinal
