import PeirceLean.Connexion.Immediat
import PeirceLean.Connexion.Instant

/-!
  Quand rien n'est pleinement identique à soi. Enquête E009.

  Peirce, mai 1896, manuscrit 787 (SWS 62) : « The vagueness of every idea deprives it of absolute
  identity even with itself. »
  https://rayons.kenoseme.fr/lire/Peirce2020Charles?page=70&passage=The%20vagueness%20of%20every%20idea%20deprives%20it%20of%20absolute%20identity%20even%20with%20itself.

  Jusqu'ici, l'identité graduée supposait que chaque individu soit pleinement lui-même. On retire
  cette clause. Il reste une relation symétrique et transitive, à valeurs graduées : c'est la notion
  de Fourman et Scott, qui lisent le degré de « a est a » comme le degré auquel a existe. Peirce parle,
  lui, du vague d'une idée. Les théorèmes généraux ne dépendent pas de la lecture choisie. Les deux
  exemples de la fin répondent chacun à l'une des deux : dans le premier, un individu n'est lui-même
  qu'un temps ; dans le second, « a est a » n'est jamais refusé, sans être pleinement vrai.
-/

open TopologicalSpace

namespace AvecSoi

open Fusion

/-- Une identité graduée où « a est a » peut n'être pas pleinement vrai. -/
structure IdentitePartielle (H : Type*) [HeytingAlgebra H] (A : Type*) where
  eg : A → A → H
  symm : ∀ a b, eg a b = eg b a
  trans : ∀ a b c, eg a b ⊓ eg b c ≤ eg a c

section General

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Le degré auquel a est lui-même. -/
def soi (I : IdentitePartielle H A) (a : A) : H := I.eg a a

/-- Aucun individu n'est plus identique à un autre qu'à lui-même. -/
theorem eg_le_soi (I : IdentitePartielle H A) (a b : A) : I.eg a b ≤ soi I a := by
  have h := I.trans a b a
  rw [I.symm b a, inf_idem] at h
  exact h

theorem eg_le_soi_droite (I : IdentitePartielle H A) (a b : A) : I.eg a b ≤ soi I b := by
  rw [I.symm a b]
  exact eg_le_soi I b a

/-- Une sous-collection possible. Aucun individu n'en fait partie plus qu'il n'est lui-même, et ce
qui vaut de a vaut de b, dans la mesure où a est b. -/
structure EstSousCollection (I : IdentitePartielle H A) (P : A → H) : Prop where
  borne : ∀ a, P a ≤ soi I a
  respecte : ∀ a b, P a ⊓ I.eg a b ≤ P b

/-- On ne peut pas couper la collection : si deux sous-collections la répartissent sans reste et
sans partage, l'une des deux est tout. -/
def Indivisible (I : IdentitePartielle H A) : Prop :=
  ∀ P Q : A → H, EstSousCollection I P → EstSousCollection I Q →
    (∀ a, P a ⊔ Q a = soi I a) → (∀ a, P a ⊓ Q a = ⊥) →
      (∀ a, P a = soi I a) ∨ ∀ a, Q a = soi I a

/-- L'identité graduée des autres fichiers, où chacun est pleinement lui-même. -/
def pleine (I : Identite H A) : IdentitePartielle H A := ⟨I.eg, I.symm, I.trans⟩

/-- Quand chacun est pleinement lui-même, on retrouve l'ancienne définition. -/
theorem indivisible_pleine (I : Identite H A) :
    Indivisible (pleine I) ↔ Cohesion.Indivisible I := by
  have hs : ∀ a, soi (pleine I) a = ⊤ := fun a => I.refl a
  constructor
  · intro h P Q hP hQ h1 h2
    rcases h P Q ⟨fun a => by rw [hs a]; exact le_top, hP⟩
      ⟨fun a => by rw [hs a]; exact le_top, hQ⟩ (fun a => (h1 a).trans (hs a).symm) h2 with h3 | h3
    · exact Or.inl fun a => (h3 a).trans (hs a)
    · exact Or.inr fun a => (h3 a).trans (hs a)
  · intro h P Q hP hQ h1 h2
    rcases h P Q hP.respecte hQ.respecte (fun a => (h1 a).trans (hs a)) h2 with h3 | h3
    · exact Or.inl fun a => (h3 a).trans (hs a).symm
    · exact Or.inr fun a => (h3 a).trans (hs a).symm

/-- **La perte des identités distinctes ne demande pas une pleine identité avec soi.** Si une
collection ne peut pas être coupée, et si deux de ses individus au moins ne sont pas rien, il y a deux
individus qui ne sont pas distincts l'un de l'autre. -/
theorem fusion_sans_identite_pleine (I : IdentitePartielle H A) (hI : Indivisible I) {a b : A}
    (hab : a ≠ b) (ha : soi I a ≠ ⊥) (hb : soi I b ≠ ⊥) :
    ∃ x y, x ≠ y ∧ I.eg x y ≠ ⊥ := by
  classical
  by_contra hno
  have hno' : ∀ x y, x ≠ y → I.eg x y = ⊥ := by
    intro x y hxy
    by_contra h
    exact hno ⟨x, y, hxy, h⟩
  have hsous : ∀ P : A → H, (∀ x, P x ≤ soi I x) → EstSousCollection I P := by
    intro P hP
    refine ⟨hP, fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact inf_le_left
    · rw [hno' x y hxy, inf_bot_eq]
      exact bot_le
  rcases hI (fun x => if x = a then soi I x else ⊥) (fun x => if x = a then ⊥ else soi I x)
    (hsous _ fun x => by by_cases h : x = a <;> simp [h])
    (hsous _ fun x => by by_cases h : x = a <;> simp [h])
    (fun x => by by_cases h : x = a <;> simp [h])
    (fun x => by by_cases h : x = a <;> simp [h]) with h | h
  · have h1 : (if b = a then soi I b else ⊥) = soi I b := h b
    rw [ite_eq_right (Ne.symm hab)] at h1
    exact hb h1.symm
  · have h1 : (if a = a then (⊥ : H) else soi I a) = soi I a := h a
    rw [ite_eq_left rfl] at h1
    exact ha h1.symm

/-- L'autre voie, celle de 1898, n'en demande pas davantage : si une collection égale ses
sous-collections possibles, et si aucun individu n'est rien, ses individus ne sont pas tous distincts
les uns des autres. -/
theorem multitude_sans_identite_pleine (I : IdentitePartielle H A) (hs : ∀ a, soi I a ≠ ⊥)
    (f : A → {P : A → H // EstSousCollection I P}) (hf : Function.Surjective f) :
    ∃ a b, a ≠ b ∧ I.eg a b ≠ ⊥ := by
  by_contra hno
  have hno' : ∀ a b, a ≠ b → I.eg a b = ⊥ := by
    intro a b hab
    by_contra h
    exact hno ⟨a, b, hab, h⟩
  have hdiag : EstSousCollection I (fun a => soi I a ⊓ ((f a).1 a)ᶜ) := by
    refine ⟨fun a => inf_le_left, fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab
      exact inf_le_left
    · rw [hno' a b hab, inf_bot_eq]
      exact bot_le
  obtain ⟨a, ha⟩ := hf ⟨_, hdiag⟩
  have h : (f a).1 a = soi I a ⊓ ((f a).1 a)ᶜ := congrFun (congrArg Subtype.val ha) a
  have h1 : (f a).1 a = ⊥ := le_compl_self.mp (h.le.trans inf_le_right)
  rw [h1, compl_bot, inf_top_eq] at h
  exact hs a h.symm

/-! ### Couper et être lié -/

/-- Deux individus sont immédiatement liés s'ils se confondent en partie. -/
def Lies (I : IdentitePartielle H A) (x y : A) : Prop := I.eg x y ≠ ⊥

/-- Ils sont liés de proche en proche s'il y a de l'un à l'autre une suite finie d'individus, chacun
immédiatement lié au suivant. -/
def DeProcheEnProche (I : IdentitePartielle H A) (x y : A) : Prop :=
  Relation.ReflTransGen (Lies I) x y

/-- Dans une collection qu'on ne peut pas couper, deux individus qui ne sont pas rien sont liés de
proche en proche. -/
theorem lies_si_indivisible (I : IdentitePartielle H A) (hI : Indivisible I) {x y : A}
    (hx : soi I x ≠ ⊥) (hy : soi I y ≠ ⊥) : DeProcheEnProche I x y := by
  classical
  have hP : EstSousCollection I (fun z => if DeProcheEnProche I x z then soi I z else ⊥) := by
    refine ⟨fun z => ?_, fun a b => ?_⟩
    · show (if DeProcheEnProche I x z then soi I z else ⊥) ≤ soi I z
      by_cases h : DeProcheEnProche I x z
      · exact le_of_eq (ite_eq_left h)
      · exact (le_of_eq (ite_eq_right h)).trans bot_le
    · show (if DeProcheEnProche I x a then soi I a else ⊥) ⊓ I.eg a b ≤
        if DeProcheEnProche I x b then soi I b else ⊥
      by_cases ha : DeProcheEnProche I x a
      · by_cases hab : I.eg a b = ⊥
        · rw [hab, inf_bot_eq]
          exact bot_le
        · have hb : DeProcheEnProche I x b := Relation.ReflTransGen.tail ha hab
          rw [ite_eq_left hb]
          exact inf_le_right.trans (eg_le_soi_droite I a b)
      · rw [ite_eq_right ha, bot_inf_eq]
        exact bot_le
  have hQ : EstSousCollection I (fun z => if DeProcheEnProche I x z then ⊥ else soi I z) := by
    refine ⟨fun z => ?_, fun a b => ?_⟩
    · show (if DeProcheEnProche I x z then ⊥ else soi I z) ≤ soi I z
      by_cases h : DeProcheEnProche I x z
      · exact (le_of_eq (ite_eq_left h)).trans bot_le
      · exact le_of_eq (ite_eq_right h)
    · show (if DeProcheEnProche I x a then ⊥ else soi I a) ⊓ I.eg a b ≤
        if DeProcheEnProche I x b then ⊥ else soi I b
      by_cases hb : DeProcheEnProche I x b
      · by_cases hab : I.eg a b = ⊥
        · rw [hab, inf_bot_eq]
          exact bot_le
        · have hba : Lies I b a := by
            show I.eg b a ≠ ⊥
            rw [I.symm b a]
            exact hab
          have ha : DeProcheEnProche I x a := Relation.ReflTransGen.tail hb hba
          rw [ite_eq_left ha, bot_inf_eq]
          exact bot_le
      · rw [ite_eq_right hb]
        exact inf_le_right.trans (eg_le_soi_droite I a b)
  rcases hI _ _ hP hQ (fun z => by by_cases h : DeProcheEnProche I x z <;> simp [h])
    (fun z => by by_cases h : DeProcheEnProche I x z <;> simp [h]) with h | h
  · by_contra hxy
    have h1 : (if DeProcheEnProche I x y then soi I y else ⊥) = soi I y := h y
    rw [ite_eq_right hxy] at h1
    exact hy h1.symm
  · have hxx : DeProcheEnProche I x x := Relation.ReflTransGen.refl
    have h1 : (if DeProcheEnProche I x x then (⊥ : H) else soi I x) = soi I x := h x
    rw [ite_eq_left hxx] at h1
    exact absurd h1.symm hx

/-- Dans l'autre sens : la collection ne peut pas être coupée si chaque individu est d'un seul
tenant, et si deux individus quelconques qui ne sont pas rien sont liés de proche en proche. -/
theorem indivisible_si_lies (I : IdentitePartielle H A)
    (hsoi : ∀ (a : A) (u v : H), u ⊔ v = soi I a → u ⊓ v = ⊥ → u = soi I a ∨ v = soi I a)
    (hI : ∀ x y, soi I x ≠ ⊥ → soi I y ≠ ⊥ → DeProcheEnProche I x y) : Indivisible I := by
  intro P Q hP hQ htop hbot
  have dich : ∀ a, P a = soi I a ∨ Q a = soi I a := fun a => hsoi a _ _ (htop a) (hbot a)
  by_contra hno
  rw [not_or] at hno
  push Not at hno
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hno
  have hQx : Q x = soi I x := (dich x).resolve_left hx
  have hx0 : soi I x ≠ ⊥ := fun h => hx (le_antisymm (hP.borne x) (h.le.trans bot_le))
  have hy0 : soi I y ≠ ⊥ := fun h => hy (le_antisymm (hQ.borne y) (h.le.trans bot_le))
  have key : ∀ z, DeProcheEnProche I x z → Q z = soi I z := by
    intro z hz
    change Relation.ReflTransGen (Lies I) x z at hz
    induction hz with
    | refl => exact hQx
    | @tail b c _ hbc ih =>
      have hbc' : I.eg b c ≠ ⊥ := hbc
      rcases dich c with h | h
      · have h1 : I.eg b c ≤ Q c := by
          refine le_trans (le_inf ?_ le_rfl) (hQ.respecte b c)
          rw [ih]
          exact eg_le_soi I b c
        have h2 : I.eg b c ≤ P c := by
          rw [h]
          exact eg_le_soi_droite I b c
        exact absurd (le_bot_iff.mp ((le_inf h2 h1).trans (hbot c).le)) hbc'
      · exact h
  exact hy (key y (hI x y hx0 hy0))

/-- Le cercle que Peirce craint en 1908 demeure. Si la collection ne peut pas être coupée, le temps
que ses individus occupent ensemble est d'un seul tenant : si on le partage en deux, tous sont d'un
même côté. -/
theorem temps_occupe_d_un_seul_tenant (I : IdentitePartielle H A) (hI : Indivisible I) (u v : H)
    (h1 : ∀ a, soi I a ≤ u ⊔ v) (h2 : u ⊓ v = ⊥) :
    (∀ a, soi I a ≤ u) ∨ ∀ a, soi I a ≤ v := by
  have hsous : ∀ w : H, EstSousCollection I (fun a => soi I a ⊓ w) := by
    intro w
    refine ⟨fun a => inf_le_left, fun a b => ?_⟩
    exact le_inf (inf_le_right.trans (eg_le_soi_droite I a b)) (inf_le_left.trans inf_le_right)
  have h3 : ∀ a, soi I a ⊓ u ⊔ soi I a ⊓ v = soi I a := by
    intro a
    rw [← inf_sup_left]
    exact inf_eq_left.mpr (h1 a)
  have h4 : ∀ a, soi I a ⊓ u ⊓ (soi I a ⊓ v) = ⊥ := fun a =>
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans h2.le)
  rcases hI _ _ (hsous u) (hsous v) h3 h4 with h | h
  · exact Or.inl fun a => inf_eq_left.mp (h a)
  · exact Or.inr fun a => inf_eq_left.mp (h a)

/-! ### Prendre chaque individu pendant une durée seulement -/

/-- Les individus d'une collection, chacun pris pendant l'une des durées d. -/
def pendant (I : Identite H A) {D : Type*} (d : D → H) : IdentitePartielle H (A × D) where
  eg x y := I.eg x.1 y.1 ⊓ (d x.2 ⊓ d y.2)
  symm x y := by
    show I.eg x.1 y.1 ⊓ (d x.2 ⊓ d y.2) = I.eg y.1 x.1 ⊓ (d y.2 ⊓ d x.2)
    rw [I.symm x.1 y.1, inf_comm (d x.2) (d y.2)]
  trans x y z := by
    show I.eg x.1 y.1 ⊓ (d x.2 ⊓ d y.2) ⊓ (I.eg y.1 z.1 ⊓ (d y.2 ⊓ d z.2)) ≤
      I.eg x.1 z.1 ⊓ (d x.2 ⊓ d z.2)
    refine le_inf ?_ (le_inf ?_ ?_)
    · exact (inf_le_inf inf_le_left inf_le_left).trans (I.trans _ _ _)
    · exact inf_le_left.trans (inf_le_right.trans inf_le_left)
    · exact inf_le_right.trans (inf_le_right.trans inf_le_right)

theorem soi_pendant (I : Identite H A) {D : Type*} (d : D → H) (x : A × D) :
    soi (pendant I d) x = d x.2 := by
  show I.eg x.1 x.1 ⊓ (d x.2 ⊓ d x.2) = d x.2
  rw [I.refl, top_inf_eq, inf_idem]

/-- Une collection qu'on ne peut pas couper ne peut pas l'être davantage quand on prend chaque
individu pendant une durée seulement. On demande que chaque durée soit d'un seul tenant, que deux
durées empiètent toujours l'une sur l'autre, et que rien n'arrive en dehors d'elles. -/
theorem pendant_indivisible [Nontrivial H] [Nonempty A] (I : Identite H A)
    (hI : Cohesion.Indivisible I) {D : Type*} (d : D → H)
    (hd : ∀ (i : D) (u v : H), u ⊔ v = d i → u ⊓ v = ⊥ → u = d i ∨ v = d i)
    (hempiete : ∀ i j, d i ⊓ d j ≠ ⊥) (hcouvre : ∀ u : H, u ≠ ⊥ → ∃ i, u ⊓ d i ≠ ⊥) :
    Indivisible (pendant I d) := by
  refine indivisible_si_lies _ (fun x u v h1 h2 => ?_) (fun x y _ _ => ?_)
  · rw [soi_pendant] at h1 ⊢
    exact hd x.2 u v h1 h2
  · have meme : ∀ (a : A) (i j : D), DeProcheEnProche (pendant I d) (a, i) (a, j) := by
      intro a i j
      refine Relation.ReflTransGen.single ?_
      show I.eg a a ⊓ (d i ⊓ d j) ≠ ⊥
      rw [I.refl, top_inf_eq]
      exact hempiete i j
    have pas : ∀ b, Immediat.DeProcheEnProche I x.1 b →
        ∀ j, DeProcheEnProche (pendant I d) x (b, j) := by
      intro b hb
      change Relation.ReflTransGen (Immediat.Lies I) x.1 b at hb
      induction hb with
      | refl => exact fun j => meme x.1 x.2 j
      | @tail b c _ hbc ih =>
        intro j
        obtain ⟨i, hi⟩ := hcouvre (I.eg b c) hbc
        have h1 : DeProcheEnProche (pendant I d) (b, i) (c, i) := by
          refine Relation.ReflTransGen.single ?_
          show I.eg b c ⊓ (d i ⊓ d i) ≠ ⊥
          rw [inf_idem]
          exact hi
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans (ih i) h1) (meme c i j)
    exact pas y.1 (((Immediat.indivisible_ssi_lies I).mp hI).2 x.1 y.1) y.2

end General

section Couvrir

variable {H : Type*} [Order.Frame H] {A : Type*}

/-- Il suffit même que les durées, prises ensemble, couvrent tout. Elles peuvent être faites de
plusieurs morceaux. -/
theorem pendant_indivisible_si_couvre (I : Identite H A) (hI : Cohesion.Indivisible I)
    {D : Type*} (d : D → H) (hd : ⨆ i, d i = ⊤) : Indivisible (pendant I d) := by
  intro P Q hP hQ htop hbot
  have hsoi : ∀ a i, soi (pendant I d) (a, i) = d i := fun a i => soi_pendant I d (a, i)
  have hresp : ∀ R : A × D → H, EstSousCollection (pendant I d) R →
      Respecte I (fun a => ⨆ i, R (a, i)) := by
    intro R hR a b
    show (⨆ i, R (a, i)) ⊓ I.eg a b ≤ ⨆ i, R (b, i)
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_trans ?_ (le_iSup (fun i => R (b, i)) i)
    refine le_trans (le_inf inf_le_left ?_) (hR.respecte (a, i) (b, i))
    show R (a, i) ⊓ I.eg a b ≤ I.eg a b ⊓ (d i ⊓ d i)
    rw [inf_idem]
    exact le_inf inf_le_right (inf_le_left.trans ((hR.borne (a, i)).trans (hsoi a i).le))
  have hcroise : ∀ a i j, P (a, i) ⊓ Q (a, j) = ⊥ := by
    intro a i j
    refine le_bot_iff.mp (le_trans (le_inf ?_ inf_le_right) (hbot (a, j)).le)
    refine le_trans (le_inf inf_le_left ?_) (hP.respecte (a, i) (a, j))
    show P (a, i) ⊓ Q (a, j) ≤ I.eg a a ⊓ (d i ⊓ d j)
    rw [I.refl, top_inf_eq]
    exact inf_le_inf ((hP.borne (a, i)).trans (hsoi a i).le)
      ((hQ.borne (a, j)).trans (hsoi a j).le)
  have h1 : ∀ a, (⨆ i, P (a, i)) ⊔ (⨆ i, Q (a, i)) = ⊤ := by
    intro a
    rw [← iSup_sup_eq]
    exact (iSup_congr fun i => (htop (a, i)).trans (hsoi a i)).trans hd
  have h2 : ∀ a, (⨆ i, P (a, i)) ⊓ (⨆ i, Q (a, i)) = ⊥ := by
    intro a
    rw [iSup_inf_eq]
    refine iSup_eq_bot.mpr fun i => ?_
    rw [inf_iSup_eq]
    exact iSup_eq_bot.mpr fun j => hcroise a i j
  rcases hI _ _ (hresp P hP) (hresp Q hQ) h1 h2 with h | h
  · left
    rintro ⟨a, i⟩
    have h3 : (⨆ j, P (a, j)) = ⊤ := h a
    have h4 : Q (a, i) = ⊥ := by
      have h5 : (⨆ j, P (a, j)) ⊓ Q (a, i) = ⊥ := by
        rw [iSup_inf_eq]
        exact iSup_eq_bot.mpr fun j => hcroise a j i
      rwa [h3, top_inf_eq] at h5
    have h6 := htop (a, i)
    rwa [h4, sup_bot_eq] at h6
  · right
    rintro ⟨a, i⟩
    have h3 : (⨆ j, Q (a, j)) = ⊤ := h a
    have h4 : P (a, i) = ⊥ := by
      have h5 : P (a, i) ⊓ (⨆ j, Q (a, j)) = ⊥ := by
        rw [inf_iSup_eq]
        exact iSup_eq_bot.mpr fun j => hcroise a i j
      rwa [h3, inf_top_eq] at h5
    have h6 := htop (a, i)
    rwa [h4, bot_sup_eq] at h6

end Couvrir

/-! ### Premier exemple : n'être soi qu'un temps -/

/-- Un intervalle est d'un seul tenant. -/
theorem intervalle_d_un_seul_tenant (a b : ℝ) (u v : Opens ℝ)
    (h1 : u ⊔ v = ⟨Set.Ioo a b, isOpen_Ioo⟩) (h2 : u ⊓ v = ⊥) :
    u = ⟨Set.Ioo a b, isOpen_Ioo⟩ ∨ v = ⟨Set.Ioo a b, isOpen_Ioo⟩ := by
  by_cases hu : u = ⊥
  · rw [hu, bot_sup_eq] at h1
    exact Or.inr h1
  by_cases hv : v = ⊥
  · rw [hv, sup_bot_eq] at h1
    exact Or.inl h1
  exfalso
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty u).mp hu
  obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty v).mp hv
  have hmem : ∀ z, z ∈ u ∨ z ∈ v ↔ z ∈ Set.Ioo a b := by
    intro z
    have h3 : z ∈ u ⊔ v ↔ z ∈ (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) := by rw [h1]
    exact Opens.mem_sup.symm.trans h3
  have hsub : Set.Ioo a b ⊆ (u : Set ℝ) ∪ (v : Set ℝ) := fun z hz => (hmem z).mpr hz
  obtain ⟨z, -, hz⟩ := isPreconnected_Ioo (u : Set ℝ) (v : Set ℝ) u.isOpen v.isOpen hsub
    ⟨x, (hmem x).mp (Or.inl hx), hx⟩ ⟨y, (hmem y).mp (Or.inr hy), hy⟩
  have hz' : z ∈ u ⊓ v := Opens.mem_inf.mpr hz
  exact PlaceEtCohesion.pas_vide hz' h2

/-- La durée qui va de -(n+1) à n+1. -/
def duree (n : ℕ) : Opens ℝ := ⟨Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), isOpen_Ioo⟩

theorem dans_duree {t : ℝ} {n : ℕ} (h : |t| < (n : ℝ) + 1) : t ∈ duree n := abs_lt.mp h

theorem durees_empietent (n m : ℕ) : duree n ⊓ duree m ≠ ⊥ := by
  have h : ∀ k : ℕ, |(0 : ℝ)| < (k : ℝ) + 1 := by
    intro k
    rw [abs_zero]
    positivity
  exact PlaceEtCohesion.pas_vide (t := 0) (Opens.mem_inf.mpr ⟨dans_duree (h n), dans_duree (h m)⟩)

theorem rien_en_dehors (u : Opens ℝ) (hu : u ≠ ⊥) : ∃ n, u ⊓ duree n ≠ ⊥ := by
  obtain ⟨t, ht⟩ := (Opens.ne_bot_iff_nonempty u).mp hu
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ⟨n, PlaceEtCohesion.pas_vide (t := t)
    (Opens.mem_inf.mpr ⟨ht, dans_duree (hn.trans (lt_add_one _))⟩)⟩

theorem duree_bornee (n : ℕ) : duree n ≠ ⊤ := by
  intro h
  have h1 : (n : ℝ) + 1 ∈ duree n := by
    rw [h]
    exact Opens.mem_top _
  have h2 : -((n : ℝ) + 1) < (n : ℝ) + 1 ∧ (n : ℝ) + 1 < (n : ℝ) + 1 := h1
  exact lt_irrefl _ h2.2

/-- Les points de la ligne cohésive déjà construite (`PlacePotentielle.etage`), chacun pris pendant
une durée bornée. -/
noncomputable def ligne : IdentitePartielle (Opens ℝ) (C(ℝ, ℝ) × ℕ) :=
  pendant PlacePotentielle.etage.identite duree

/-- On ne peut pas couper cette ligne. -/
theorem ligne_sans_identite_pleine : Indivisible ligne :=
  pendant_indivisible _ (PlacePotentielle.indivisible PlacePotentielle.etage) duree
    (fun n u v h1 h2 => intervalle_d_un_seul_tenant (-((n : ℝ) + 1)) ((n : ℝ) + 1) u v h1 h2)
    durees_empietent rien_en_dehors

/-- Et rien n'y est pleinement identique à quoi que ce soit, pas même à soi. -/
theorem jamais_pleinement (x y : C(ℝ, ℝ) × ℕ) : ligne.eg x y ≠ ⊤ := by
  intro h
  have h1 : ligne.eg x y ≤ duree x.2 := inf_le_right.trans inf_le_left
  rw [h, top_le_iff] at h1
  exact duree_bornee x.2 h1

/-- Hors de sa durée, « a est a » est refusé : a n'y est pas. -/
theorem refuse_hors_de_sa_duree (x : C(ℝ, ℝ) × ℕ) : (soi ligne x)ᶜ ≠ ⊥ := by
  have h : soi ligne x = duree x.2 := soi_pendant _ _ x
  rw [h]
  refine PlaceEtCohesion.pas_vide (t := (x.2 : ℝ) + 2) ?_
  have h1 : (x.2 : ℝ) + 2 ∈ interior ((duree x.2 : Set ℝ))ᶜ := by
    refine mem_interior.mpr ⟨Set.Ioi ((x.2 : ℝ) + 1), fun s hs => ?_, isOpen_Ioi, ?_⟩
    · refine (Set.mem_compl_iff _ _).mpr fun hs' => ?_
      have h2 : (x.2 : ℝ) + 1 < s := hs
      have h3 : -((x.2 : ℝ) + 1) < s ∧ s < (x.2 : ℝ) + 1 := hs'
      exact lt_asymm h2 h3.2
    · show (x.2 : ℝ) + 1 < (x.2 : ℝ) + 2
      linarith
  rw [← Opens.coe_compl_eq_interior_compl] at h1
  exact h1

/-! ### Second exemple : une identité avec soi jamais refusée, jamais pleine -/

/-- Toutes les occasions, sauf l'instant x. -/
def saufEn (x : ℝ) : Opens ℝ := Instant.autour fun t => t ≠ x

theorem sauf_en_couvre : ⨆ x, saufEn x = ⊤ := by
  rw [eq_top_iff]
  intro t _
  have h : t ∈ saufEn (t + 1) := by
    show t ∈ ((Instant.autour fun s => s ≠ t + 1 : Opens ℝ) : Set ℝ)
    rw [Instant.autour_autre]
    exact Set.mem_compl_singleton_iff.mpr (ne_of_lt (lt_add_one t))
  exact (le_iSup saufEn (t + 1)) h

theorem sauf_en_incomplet (x : ℝ) : saufEn x ≠ ⊤ := by
  intro h
  have h1 : x ∈ saufEn x := by
    rw [h]
    exact Opens.mem_top _
  have h2 : x ∈ ((Instant.autour fun s => s ≠ x : Opens ℝ) : Set ℝ) := h1
  rw [Instant.autour_autre] at h2
  exact Set.mem_compl_singleton_iff.mp h2 rfl

/-- Les points de la même ligne, chacun pris partout sauf en un instant. -/
noncomputable def ligneVague : IdentitePartielle (Opens ℝ) (C(ℝ, ℝ) × ℝ) :=
  pendant PlacePotentielle.etage.identite saufEn

/-- On ne peut pas couper cette ligne non plus. -/
theorem ligne_vague_indivisible : Indivisible ligneVague :=
  pendant_indivisible_si_couvre _ (PlacePotentielle.indivisible PlacePotentielle.etage) saufEn
    sauf_en_couvre

/-- Rien n'y est pleinement identique à quoi que ce soit, pas même à soi : « it is impossible that
A and B should be determinately exactly the same » (SWS 62). -/
theorem vague_jamais_pleinement (x y : C(ℝ, ℝ) × ℝ) : ligneVague.eg x y ≠ ⊤ := by
  intro h
  have h1 : ligneVague.eg x y ≤ saufEn x.2 := inf_le_right.trans inf_le_left
  rw [h, top_le_iff] at h1
  exact sauf_en_incomplet x.2 h1

/-- Et pourtant « a est a » n'est refusé à aucune occasion. L'individu est indéterminé quant à son
identité avec soi, au lieu de ne pas exister. -/
theorem vague_jamais_refuse (x : C(ℝ, ℝ) × ℝ) : (soi ligneVague x)ᶜ = ⊥ := by
  have h : soi ligneVague x = saufEn x.2 := soi_pendant _ _ x
  rw [h]
  exact Instant.refus_autre x.2

end AvecSoi
