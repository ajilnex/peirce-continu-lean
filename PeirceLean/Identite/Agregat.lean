import PeirceLean.Identite.Fusion

/-!
  Peut-on réunir toutes les multitudes en une collection qui égale ses sous-collections ?
  Enquête E013.
-/

open Cardinal

universe u v

namespace Fusion

section Agregat

variable {H : Type v} [Order.Frame H] {A : Type u}

/-- Une famille indexée par une sous-collection, graduée par un degré w, respecte
l'identité. -/
theorem respecte_famille (I : Identite H A) {ι : Type*} (w : ι → H) (s : ι → A) :
    Respecte I (fun a => ⨆ i, w i ⊓ I.eg (s i) a) := by
  intro a b
  show (⨆ i, w i ⊓ I.eg (s i) a) ⊓ I.eg a b ≤ ⨆ i, w i ⊓ I.eg (s i) b
  rw [iSup_inf_eq]
  refine iSup_mono fun i => ?_
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  exact le_trans (inf_le_inf_right _ inf_le_right) (I.trans _ _ _)

theorem pas_plus_nombreuses {I : Identite H A} (f : A → SousCollection I)
    (hf : Function.Surjective f) {P : Type u} (F : P → SousCollection I)
    (hF : Function.Injective F) : #P ≤ #A := by
  choose g hg using fun p => hf (F p)
  refine Cardinal.mk_le_of_injective (f := g) fun p q h => hF ?_
  rw [← hg p, ← hg q, h]

/-- Ce qui reste après n divisions. -/
def reste (k : H → H) : ℕ → H
  | 0 => ⊤
  | n + 1 => k (reste k n)

/-- Si tout degré non nul se divise en deux degrés non nuls sans partage, il existe une suite
infinie de degrés non nuls sans partage. -/
theorem suite_sans_partage [Nontrivial H]
    (h : ∀ w : H, w ≠ ⊥ → ∃ x y, x ≤ w ∧ y ≤ w ∧ x ≠ ⊥ ∧ y ≠ ⊥ ∧ x ⊓ y = ⊥) :
    ∃ w : ℕ → H, (∀ n, w n ≠ ⊥) ∧ ∀ m n, m ≠ n → w m ⊓ w n = ⊥ := by
  choose! g k hg hk hg0 hk0 hd using h
  have hr0 : ∀ n, reste k n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact top_ne_bot
    | succ n ih => exact hk0 _ ih
  have hanti : ∀ m n, m ≤ n → reste k n ≤ reste k m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (hk _ (hr0 _)).trans ih
  have hlt : ∀ m n, m < n → g (reste k m) ⊓ g (reste k n) = ⊥ := by
    intro m n hmn
    have h1 : g (reste k n) ≤ k (reste k m) := (hg _ (hr0 n)).trans (hanti (m + 1) n hmn)
    exact le_bot_iff.mp ((inf_le_inf_left _ h1).trans (hd _ (hr0 m)).le)
  refine ⟨fun n => g (reste k n), fun n => hg0 _ (hr0 n), fun m n hmn => ?_⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt m n h
  · rw [inf_comm]
    exact hlt n m h

/-- Premier cas : avec une suite de degrés sans partage, on peut choisir un individu dans
chacune des collections, indépendamment, et chaque choix donne une sous-collection. -/
theorem choix_donne_sous_collection (I : Identite H A) (D : ℕ → Set A)
    (hD : ∀ n, ∀ a ∈ D n, ∀ b ∈ D n, a ≠ b → I.eg a b = ⊥)
    (w : ℕ → H) (hw : ∀ n, w n ≠ ⊥) (hww : ∀ m n, m ≠ n → w m ⊓ w n = ⊥) :
    ∃ F : (∀ n, D n) → SousCollection I, Function.Injective F := by
  refine ⟨fun s => ⟨_, respecte_famille I w fun n => (s n).1⟩, fun s t hst => ?_⟩
  funext n
  by_contra hne
  apply hw n
  have h0 : I.eg (t n).1 (s n).1 = ⊥ :=
    hD n _ (t n).2 _ (s n).2 fun h => hne (Subtype.ext h.symm)
  have h1 : (⨆ m, w m ⊓ I.eg (s m).1 (s n).1) = ⨆ m, w m ⊓ I.eg (t m).1 (s n).1 :=
    congrFun (congrArg Subtype.val hst) (s n).1
  have h2 : w n ≤ ⨆ m, w m ⊓ I.eg (s m).1 (s n).1 := by
    refine le_trans ?_ (le_iSup (fun m => w m ⊓ I.eg (s m).1 (s n).1) n)
    show w n ≤ w n ⊓ I.eg (s n).1 (s n).1
    rw [I.refl, inf_top_eq]
  rw [h1] at h2
  have h3 : w n = ⨆ m, w n ⊓ (w m ⊓ I.eg (t m).1 (s n).1) := by
    rw [← inf_iSup_eq]
    exact (inf_eq_left.mpr h2).symm
  have h4 : (⨆ m, w n ⊓ (w m ⊓ I.eg (t m).1 (s n).1)) ≤ ⊥ := by
    refine iSup_le fun m => ?_
    by_cases hmn : m = n
    · rw [hmn, h0, inf_bot_eq, inf_bot_eq]
    · rw [← inf_assoc, hww n m (Ne.symm hmn), bot_inf_eq]
  rw [← h3] at h4
  exact le_bot_iff.mp h4

/-- Second cas : si un degré w ne se divise pas, « ne pas être distincts sous w » est une
relation d'équivalence, et chaque groupe de classes donne une sous-collection. -/
theorem classes_donnent_sous_collection (I : Identite H A) (w : H) (hw : w ≠ ⊥)
    (hind : ∀ x y : H, x ≤ w → y ≤ w → x ≠ ⊥ → y ≠ ⊥ → x ⊓ y ≠ ⊥) :
    ∃ (Q : Type u) (cl : A → Q), Function.Surjective cl ∧
      (∀ a b, cl a = cl b → I.eg a b ≠ ⊥) ∧
      ∃ F : Set Q → SousCollection I, Function.Injective F := by
  let s : Setoid A :=
    { r := fun a b => I.eg a b ⊓ w ≠ ⊥
      iseqv :=
        { refl := fun a => by
            show I.eg a a ⊓ w ≠ ⊥
            rw [I.refl, top_inf_eq]
            exact hw
          symm := fun {a b} h => by
            show I.eg b a ⊓ w ≠ ⊥
            rw [I.symm b a]
            exact h
          trans := fun {a b c} h1 h2 => by
            show I.eg a c ⊓ w ≠ ⊥
            have h3 := hind _ _ inf_le_right inf_le_right h1 h2
            intro h4
            apply h3
            apply le_bot_iff.mp
            rw [← h4]
            refine le_inf ?_ (inf_le_left.trans inf_le_right)
            exact le_trans (inf_le_inf inf_le_left inf_le_left) (I.trans a b c) } }
  have hcl : ∀ a b, Quotient.mk s a = Quotient.mk s b ↔ I.eg a b ⊓ w ≠ ⊥ := by
    intro a b
    exact Quotient.eq
  refine ⟨Quotient s, Quotient.mk s, Quotient.mk_surjective, fun a b h h0 => ?_, ?_⟩
  · apply (hcl a b).mp h
    rw [h0, bot_inf_eq]
  · refine ⟨fun T => ⟨_, respecte_famille I (fun _ : {a // Quotient.mk s a ∈ T} => w)
      fun a => a.1⟩, fun T U hTU => ?_⟩
    have key : ∀ (V : Set (Quotient s)) (b : A), Quotient.mk s b ∈ V ↔
        (⨆ a : {a // Quotient.mk s a ∈ V}, w ⊓ I.eg a.1 b) ≠ ⊥ := by
      intro V b
      constructor
      · intro hb h0
        apply hw
        apply le_bot_iff.mp
        rw [← h0]
        refine le_trans ?_ (le_iSup (fun a : {a // Quotient.mk s a ∈ V} => w ⊓ I.eg a.1 b) ⟨b, hb⟩)
        show w ≤ w ⊓ I.eg b b
        rw [I.refl, inf_top_eq]
      · intro h
        by_contra hb
        apply h
        rw [iSup_eq_bot]
        rintro ⟨a, ha⟩
        by_contra h1
        apply hb
        have h2 : Quotient.mk s a = Quotient.mk s b := by
          rw [hcl, inf_comm]
          exact h1
        rw [← h2]
        exact ha
    ext q
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
    have h1 : (⨆ a : {a // Quotient.mk s a ∈ T}, w ⊓ I.eg a.1 b) =
        ⨆ a : {a // Quotient.mk s a ∈ U}, w ⊓ I.eg a.1 b :=
      congrFun (congrArg Subtype.val hTU) b
    rw [key T b, key U b, h1]

/-- Une collection réunit une suite de multitudes κ 0 < κ 1 < … si elle contient, pour chaque
n, au moins κ n individus deux à deux distincts, et n'est pas plus nombreuse que leur
réunion. Une telle collection est toujours moins nombreuse que ses sous-collections possibles,
quelle que soit la façon dont les individus des différentes collections se fondent les uns
dans les autres. -/
theorem reunion_toujours_depassee [Nontrivial H] (I : Identite H A) (κ : ℕ → Cardinal.{u})
    (hinf : ℵ₀ ≤ κ 0) (hκ : ∀ n, κ n < κ (n + 1)) (hA : #A ≤ Cardinal.sum κ) (D : ℕ → Set A)
    (hcard : ∀ n, κ n ≤ #(D n))
    (hD : ∀ n, ∀ a ∈ D n, ∀ b ∈ D n, a ≠ b → I.eg a b = ⊥) (f : A → SousCollection I) :
    ¬ Function.Surjective f := by
  intro hf
  by_cases h : ∀ w : H, w ≠ ⊥ → ∃ x y, x ≤ w ∧ y ≤ w ∧ x ≠ ⊥ ∧ y ≠ ⊥ ∧ x ⊓ y = ⊥
  · obtain ⟨w, hw, hww⟩ := suite_sans_partage h
    obtain ⟨F, hF⟩ := choix_donne_sous_collection I (fun n => D (n + 1))
      (fun n => hD (n + 1)) w hw hww
    have h1 : #(∀ n, D (n + 1)) ≤ #A := pas_plus_nombreuses f hf F hF
    have h2 : Cardinal.sum κ < Cardinal.prod fun n => #(D (n + 1)) :=
      Cardinal.sum_lt_prod _ _ fun n => (hκ n).trans_le (hcard (n + 1))
    rw [Cardinal.mk_pi] at h1
    exact absurd (hA.trans_lt h2) (not_lt.mpr h1)
  · push_neg at h
    obtain ⟨w, hw, hind⟩ := h
    obtain ⟨Q, cl, -, hcl, F, hF⟩ := classes_donnent_sous_collection I w hw
      fun x y hx hy hx0 hy0 => hind x y hx hy hx0 hy0
    have h1 : #(Set Q) ≤ #A := pas_plus_nombreuses f hf F hF
    have h2 : ∀ n, κ n ≤ #Q := by
      intro n
      refine (hcard n).trans ?_
      refine Cardinal.mk_le_of_injective (f := fun a : D n => cl a.1) fun a b hab => ?_
      by_contra hne
      exact hcl _ _ hab (hD n _ a.2 _ b.2 fun h => hne (Subtype.ext h))
    have h3 : Cardinal.sum κ ≤ #Q := by
      calc Cardinal.sum κ ≤ Cardinal.sum fun _ : ℕ => #Q := Cardinal.sum_le_sum _ _ h2
        _ = ℵ₀ * #Q := by simp
        _ = #Q := Cardinal.aleph0_mul_eq (hinf.trans (h2 0))
    rw [Cardinal.mk_set] at h1
    exact absurd ((hA.trans h3).trans_lt (Cardinal.cantor _)) (not_lt.mpr h1)

end Agregat

/-- L'agrégat du manuscrit 28 (NEM 3:86-87). On réunit une collection X n de chacune des
multitudes abnumérables ; dans chacune les individus sont distincts les uns des autres.
Peirce affirme que la réunion égale la collection de ses façons d'être répartie, et que ce
n'est « not in conflict » avec la distinction des individus dans chaque partie. C'est
impossible, quelle que soit l'identité graduée entre individus de parties différentes. -/
theorem agregat_du_manuscrit_28 {H : Type v} [Order.Frame H] [Nontrivial H] (X : ℕ → Type)
    (hX : ∀ n : ℕ, #(X n) = Cardinal.beth.{0} n) (I : Identite H (Σ n, X n))
    (hD : ∀ n (a b : X n), a ≠ b → I.eg ⟨n, a⟩ ⟨n, b⟩ = ⊥) (f : (Σ n, X n) → SousCollection I) :
    ¬ Function.Surjective f := by
  refine reunion_toujours_depassee I (fun n : ℕ => Cardinal.beth.{0} n) ?_ ?_ ?_
    (fun n => Set.range fun a : X n => (⟨n, a⟩ : Σ n, X n)) ?_ ?_ f
  · show ℵ₀ ≤ Cardinal.beth.{0} ((0 : ℕ) : Ordinal.{0})
    rw [Nat.cast_zero, Cardinal.beth_zero]
  · intro n
    apply Cardinal.beth_strictMono
    exact_mod_cast Nat.lt_succ_self n
  · rw [Cardinal.mk_sigma]
    exact Cardinal.sum_le_sum _ _ fun n => (hX n).le
  · intro n
    show Cardinal.beth.{0} n ≤ _
    rw [← hX n, Cardinal.mk_range_eq _ (sigma_mk_injective (i := n))]
  · rintro n _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact hD n a b fun h => hab (by rw [h])

/-! ### Mais à chaque étage de l'échelle, l'égalité est possible -/

/-- Des individus indéterminés, aussi nombreux qu'on veut. E est une collection quelconque ;
un individu est une fonction x : E → E, qui reçoit une détermination à chaque occasion e.
La valeur de « x = y » est l'ensemble des occasions où les déterminations coïncident. -/
def occasions (E : Type u) : Identite (Set E) (E → E) where
  eg x y := {e | x e = y e}
  refl x := by
    ext e
    simp
  symm x y := by
    ext e
    exact eq_comm
  trans x y z := by
    rintro e ⟨h1, h2⟩
    exact Eq.trans h1 h2

/-- Cette collection contient autant d'individus deux à deux distincts que E… -/
theorem occasions_distincts (E : Type u) [Nonempty E] :
    ∃ g : E → (E → E), Function.Injective g ∧
      ∀ a b, a ≠ b → (occasions E).eg (g a) (g b) = ⊥ := by
  obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨fun a _ => a, fun a b hab => congrFun hab e, fun a b hab => ?_⟩
  apply le_bot_iff.mp
  intro x hx
  have hx' : a = b := hx
  exact absurd hx' hab

/-- … et elle égale la collection de ses sous-collections possibles, dès que E est infinie. -/
theorem occasions_egales (E : Type u) [Infinite E] :
    ∃ f : (E → E) → SousCollection (occasions E), Function.Surjective f := by
  let T : (E → Set E) → SousCollection (occasions E) := fun S =>
    ⟨fun x => {e | x e ∈ S e}, by
      rintro x y e ⟨h1, h2⟩
      have h2' : x e = y e := h2
      have h1' : x e ∈ S e := h1
      show y e ∈ S e
      rw [← h2']
      exact h1'⟩
  have hT : Function.Surjective T := by
    rintro ⟨P, hP⟩
    refine ⟨fun e => {k | e ∈ P (fun _ => k)}, Subtype.ext (funext fun x => ?_)⟩
    ext e
    constructor
    · intro h
      have h' : e ∈ P (fun _ => x e) := h
      exact hP (fun _ => x e) x ⟨h', rfl⟩
    · intro h
      have h' : e ∈ P x := h
      show e ∈ P (fun _ => x e)
      exact hP x (fun _ => x e) ⟨h', rfl⟩
  have hinf : ℵ₀ ≤ #E := Cardinal.aleph0_le_mk E
  have h1 : #(E → E) = 2 ^ #E := by
    rw [← Cardinal.power_def, Cardinal.power_self_eq hinf]
  have h2 : #(E → Set E) = 2 ^ #E := by
    rw [← Cardinal.power_def, Cardinal.mk_set, ← Cardinal.power_mul, Cardinal.mul_eq_self hinf]
  obtain ⟨e⟩ := Cardinal.eq.mp (h1.trans h2.symm)
  exact ⟨T ∘ e, hT.comp e.surjective⟩

end Fusion
