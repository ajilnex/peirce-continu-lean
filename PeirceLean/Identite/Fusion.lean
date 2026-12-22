import Mathlib

/-!
  De la multitude à la fusion : l'inférence de Peirce en 1898. Enquête E009.
-/

namespace Fusion

/-- Une identité graduée sur A : la valeur de « a = b » est prise dans une algèbre de
Heyting H (un « Ω-ensemble » dont tous les individus existent pleinement). -/
structure Identite (H : Type*) [HeytingAlgebra H] (A : Type*) where
  eg : A → A → H
  refl : ∀ a, eg a a = ⊤
  symm : ∀ a b, eg a b = eg b a
  trans : ∀ a b c, eg a b ⊓ eg b c ≤ eg a c

section General

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Un prédicat gradué respecte l'identité si ce qui vaut de a vaut de b,
dans la mesure où a = b. -/
def Respecte (I : Identite H A) (P : A → H) : Prop :=
  ∀ a b, P a ⊓ I.eg a b ≤ P b

/-- Les sous-collections possibles de A : les prédicats gradués qui respectent l'identité. -/
def SousCollection (I : Identite H A) := {P : A → H // Respecte I P}

theorem compl_ne_soi [Nontrivial H] (x : H) : xᶜ ≠ x := by
  intro h
  have h1 : x = ⊥ := by
    have h2 := inf_compl_self x
    rwa [h, inf_idem] at h2
  rw [h1, compl_bot] at h
  exact top_ne_bot h

/-- L'inférence de Peirce (RLT 158-159) : si une collection est aussi multitudinaire que la
collection de ses sous-collections possibles, alors ses individus ne sont pas tous distincts
les uns des autres. -/
theorem multitude_force_fusion [Nontrivial H] (I : Identite H A)
    (f : A → SousCollection I) (hf : Function.Surjective f) :
    ∃ a b, a ≠ b ∧ I.eg a b ≠ ⊥ := by
  by_contra hno
  have hno' : ∀ a b, a ≠ b → I.eg a b = ⊥ := by
    intro a b hab
    by_contra h
    exact hno ⟨a, b, hab, h⟩
  have hresp : Respecte I (fun a => ((f a).1 a)ᶜ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact inf_le_left
    · rw [hno' a b hab, inf_bot_eq]
      exact bot_le
  obtain ⟨a, ha⟩ := hf ⟨_, hresp⟩
  have h := congrFun (congrArg Subtype.val ha) a
  exact compl_ne_soi _ h.symm

/-- La limite de l'inférence : une assignation qui respecte l'identité graduée n'épuise
jamais les sous-collections. L'excès de multitude ne se voit que du point de vue de marques
extérieures, qui distinguent ce que l'identité ne distingue pas. -/
theorem cantor_interne [Nontrivial H] (I : Identite H A) (f : A → SousCollection I)
    (hr : ∀ a b c, I.eg a b ⊓ (f a).1 c ≤ (f b).1 c) : ¬ Function.Surjective f := by
  intro hf
  have hresp : Respecte I (fun a => ((f a).1 a)ᶜ) := by
    intro a b
    show ((f a).1 a)ᶜ ⊓ I.eg a b ≤ ((f b).1 b)ᶜ
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    have h1 : I.eg a b ⊓ (f b).1 b ≤ (f a).1 b := by
      rw [I.symm a b]
      exact hr b a b
    have h2 : (f a).1 b ⊓ I.eg a b ≤ (f a).1 a := by
      rw [I.symm a b]
      exact (f a).2 b a
    have h3 : ((f a).1 a)ᶜ ⊓ I.eg a b ⊓ (f b).1 b ≤ (f a).1 a := by
      refine le_trans (le_inf ?_ ?_) h2
      · exact le_trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right) h1
      · exact inf_le_left.trans inf_le_right
    have h4 : ((f a).1 a)ᶜ ⊓ I.eg a b ⊓ (f b).1 b ≤ ((f a).1 a)ᶜ :=
      inf_le_left.trans inf_le_left
    exact (le_inf h3 h4).trans (inf_compl_self _).le
  obtain ⟨a, ha⟩ := hf ⟨_, hresp⟩
  have h := congrFun (congrArg Subtype.val ha) a
  exact compl_ne_soi _ h.symm

end General

/-! ### Les individus distincts n'épuisent jamais la collection -/

section Distincts

variable {H : Type*} [Order.Frame H] {A : Type*}

/-- Pour toute famille D d'individus deux à deux distincts, la collection A est au moins
aussi multitudinaire que la collection de toutes les parties de D. -/
theorem distincts_jamais_epuisants [Nontrivial H] (I : Identite H A)
    (f : A → SousCollection I) (hf : Function.Surjective f) (D : Set A)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → I.eg a b = ⊥) :
    ∃ g : A → Set D, Function.Surjective g := by
  refine ⟨fun a => {d | (f a).1 d.1 = ⊤}, fun S => ?_⟩
  have hresp : Respecte I (fun a => ⨆ d : S, I.eg d.1.1 a) := by
    intro a b
    show (⨆ d : S, I.eg d.1.1 a) ⊓ I.eg a b ≤ ⨆ d : S, I.eg d.1.1 b
    rw [iSup_inf_eq]
    exact iSup_mono fun d => I.trans d.1.1 a b
  obtain ⟨a, ha⟩ := hf ⟨_, hresp⟩
  refine ⟨a, ?_⟩
  ext d
  have hval : (f a).1 d.1 = ⨆ e : S, I.eg e.1.1 d.1 :=
    congrFun (congrArg Subtype.val ha) d.1
  constructor
  · intro h
    have h' : (f a).1 d.1 = ⊤ := h
    by_contra hd
    have hbot : (⨆ e : S, I.eg e.1.1 d.1) = ⊥ := by
      rw [iSup_eq_bot]
      intro e
      apply hD e.1.1 e.1.2 d.1 d.2
      intro hed
      apply hd
      have : e.1 = d := Subtype.ext hed
      rw [← this]
      exact e.2
    rw [hval, hbot] at h'
    exact bot_ne_top h'
  · intro h
    show (f a).1 d.1 = ⊤
    rw [hval, eq_top_iff, ← I.refl d.1]
    exact le_iSup (fun e : S => I.eg e.1.1 d.1) ⟨d, h⟩

/-- Donc une famille d'individus deux à deux distincts est toujours strictement moins
multitudinaire que la collection : si nombreux que soient les individus distincts, il en
reste d'autres. -/
theorem distincts_moins_nombreux [Nontrivial H] (I : Identite H A)
    (f : A → SousCollection I) (hf : Function.Surjective f) (D : Set A)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → I.eg a b = ⊥) :
    Cardinal.mk D < Cardinal.mk A := by
  obtain ⟨g, hg⟩ := distincts_jamais_epuisants I f hf D hD
  calc Cardinal.mk D < 2 ^ Cardinal.mk D := Cardinal.cantor _
    _ = Cardinal.mk (Set D) := (Cardinal.mk_set).symm
    _ ≤ Cardinal.mk A := Cardinal.mk_le_of_surjective hg

end Distincts

/-! ### L'idée est cohérente : deux exemples -/

/-- La fusion totale : tous les individus sont pleinement identiques. -/
def fusionTotale (H : Type*) [HeytingAlgebra H] (A : Type*) : Identite H A where
  eg _ _ := ⊤
  refl _ := rfl
  symm _ _ := rfl
  trans _ _ _ := le_top

/-- Avec la fusion totale, une collection peut être aussi multitudinaire que ses
sous-collections possibles. -/
theorem fusion_totale_suffit (H : Type*) [HeytingAlgebra H] :
    ∃ f : H → SousCollection (fusionTotale H H), Function.Surjective f := by
  refine ⟨fun h => ⟨fun _ => h, fun _ _ => inf_le_left⟩, ?_⟩
  rintro ⟨P, hP⟩
  refine ⟨P ⊤, Subtype.ext (funext fun x => ?_)⟩
  have h1 : P ⊤ ≤ P x := le_trans (le_inf le_rfl le_top) (hP ⊤ x)
  have h2 : P x ≤ P ⊤ := le_trans (le_inf le_rfl le_top) (hP x ⊤)
  exact le_antisymm h1 h2

/-- Des nombres indéterminés. Un individu est une suite x : ℕ → ℕ ; chaque n est une occasion
de détermination, et x n le nombre obtenu à cette occasion. La valeur de « x = y » est
l'ensemble des occasions où x et y reçoivent la même détermination. -/
def indetermines : Identite (Set ℕ) (ℕ → ℕ) where
  eg x y := {n | x n = y n}
  refl x := by
    ext n
    simp
  symm x y := by
    ext n
    exact eq_comm
  trans x y z := by
    rintro n ⟨h1, h2⟩
    exact Eq.trans h1 h2

/-- La collection des nombres indéterminés est aussi multitudinaire que la collection de ses
sous-collections possibles. Pas besoin d'une classe propre : elle a la multitude du
continu. -/
theorem indetermines_aussi_multitudinaires :
    ∃ f : (ℕ → ℕ) → SousCollection indetermines, Function.Surjective f := by
  let T : (ℕ → Set ℕ) → SousCollection indetermines := fun S =>
    ⟨fun x => {n | x n ∈ S n}, by
      rintro x y n ⟨h1, h2⟩
      have h2' : x n = y n := h2
      have h1' : x n ∈ S n := h1
      show y n ∈ S n
      rw [← h2']
      exact h1'⟩
  have hT : Function.Surjective T := by
    rintro ⟨P, hP⟩
    refine ⟨fun n => {k | n ∈ P (fun _ => k)}, Subtype.ext (funext fun x => ?_)⟩
    ext n
    constructor
    · intro h
      have h' : n ∈ P (fun _ => x n) := h
      exact hP (fun _ => x n) x ⟨h', rfl⟩
    · intro h
      have h' : n ∈ P x := h
      show n ∈ P (fun _ => x n)
      exact hP x (fun _ => x n) ⟨h', rfl⟩
  have h1 : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  have h2 : Cardinal.mk (ℕ → Set ℕ) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0,
      Cardinal.continuum_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp (h1.trans h2.symm)
  exact ⟨T ∘ e, hT.comp e.surjective⟩

/-- Dans cette collection, certains individus ne sont ni partout identiques ni partout
distincts. -/
theorem indetermines_partiellement_identiques :
    ∃ x y : ℕ → ℕ, indetermines.eg x y ≠ ⊤ ∧ indetermines.eg x y ≠ ⊥ := by
  refine ⟨fun _ => 0, fun n => n, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℕ) ∈ indetermines.eg (fun _ => 0) (fun n => n) := by
      rw [h]
      trivial
    have h2 : (0 : ℕ) = 1 := h1
    exact absurd h2 (by decide)
  · intro h
    have h1 : (0 : ℕ) ∈ indetermines.eg (fun _ => 0) (fun n => n) := rfl
    rw [h] at h1
    exact h1

end Fusion
