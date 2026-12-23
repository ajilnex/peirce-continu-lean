import Mathlib

/-!
  Le même théorème, dans toute catégorie où l'on peut réunir et découper. Enquête E015.

  Une catégorie est un univers d'objets et d'applications entre eux. Elle est extensive quand la
  réunion de deux objets disjoints s'y comporte comme on l'attend : découper une réunion revient à
  découper chacun de ses deux morceaux. C'est le cas des ensembles, des espaces topologiques, des
  faisceaux, des ensembles munis d'un groupe de symétries. On ne parle plus ici de points ni de
  logique, seulement d'applications.

  Références : Carboni, Lack et Walters (1993) pour les catégories extensives ; Carboni et
  Janelidze (1996) pour les objets dont la diagonale se détache.
-/

open CategoryTheory Limits

namespace Extensif

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [FinitaryExtensive C]

/-- On ne peut pas couper X : si X est la réunion de deux parties disjointes, l'une des deux est
X tout entier. -/
def Indivisible (X : C) : Prop :=
  ∀ ⦃U V : C⦄ (i : U ⟶ X) (j : V ⟶ X),
    Nonempty (IsColimit (BinaryCofan.mk i j)) → IsIso i ∨ IsIso j

/-- Les individus de X sont distincts : parmi les couples d'individus, ceux dont les deux termes
sont le même individu se détachent des autres. -/
def Distincts (X : C) : Prop :=
  ∃ (D : C) (j : D ⟶ X ⨯ X), Nonempty (IsColimit (BinaryCofan.mk (diag X) j))

/-- Si les individus de D sont distincts, la partie de X où deux applications vers D coïncident
se détache du reste de X. -/
theorem coincidence_se_detache {X D : C} (d : Distincts D) (f g : X ⟶ D) :
    ∃ (E V : C) (e : E ⟶ X) (j : V ⟶ X), Nonempty (IsColimit (BinaryCofan.mk e j)) ∧
      e ≫ f = e ≫ g ∧ ∀ ⦃T : C⦄ (t : T ⟶ X), t ≫ f = t ≫ g → ∃ l : T ⟶ E, l ≫ e = t := by
  obtain ⟨R, r, ⟨hc⟩⟩ := d
  let k : X ⟶ D ⨯ D := prod.lift f g
  have h1 : IsPullback (pullback.fst k (diag D)) (pullback.snd k (diag D)) k (diag D) :=
    IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.fst k r) (pullback.snd k r) k r := IsPullback.of_hasPullback _ _
  have hvk := (BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ hc)
  have hcol : Nonempty (IsColimit
      (BinaryCofan.mk (pullback.fst k (diag D)) (pullback.fst k r))) :=
    (hvk (BinaryCofan.mk (pullback.fst k (diag D)) (pullback.fst k r))
      (pullback.snd k (diag D)) (pullback.snd k r) k h1.w.symm h2.w.symm).mpr ⟨h1, h2⟩
  have ef : pullback.fst k (diag D) ≫ f = pullback.snd k (diag D) := by
    have h := congrArg (fun m => m ≫ prod.fst) h1.w
    simpa [k, diag] using h
  have eg : pullback.fst k (diag D) ≫ g = pullback.snd k (diag D) := by
    have h := congrArg (fun m => m ≫ prod.snd) h1.w
    simpa [k, diag] using h
  refine ⟨_, _, _, _, hcol, ef.trans eg.symm, fun T t ht => ?_⟩
  have hw : t ≫ k = (t ≫ f) ≫ diag D := by
    simp only [k, diag, prod.comp_lift, Category.comp_id, ← ht]
  exact ⟨pullback.lift t (t ≫ f) hw, pullback.lift_fst _ _ _⟩

/-- Si X ne peut pas être coupé et si l'un de ses individus est donné, toute application de X
vers des individus distincts est constante. -/
theorem correspondance_constante {X D : C} (h : Indivisible X) (d : Distincts D) (a : ⊤_ C ⟶ X)
    (f : X ⟶ D) : f = terminal.from X ≫ a ≫ f := by
  obtain ⟨E, V, e, j, hcol, he, hu⟩ := coincidence_se_detache d f (terminal.from X ≫ a ≫ f)
  have hat : a ≫ terminal.from X = 𝟙 (⊤_ C) := terminal.hom_ext _ _
  obtain ⟨l, -⟩ := hu a (by rw [← Category.assoc a, hat, Category.id_comp])
  rcases h e j hcol with hi | hi
  · exact (cancel_epi e).mp he
  · obtain ⟨hc⟩ := hcol
    have hp := FinitaryExtensive.isPullback_initial_to_binaryCofan hc
    have h1 : IsIso (initial.to E) := hp.isIso_fst_of_isIso hi
    have hE : IsInitial E := initialIsInitial.ofIso (asIso (initial.to E))
    have h2 : IsIso l := hE.isIso_to l
    have hT : IsInitial (⊤_ C) := hE.ofIso (asIso l).symm
    have h3 : IsIso (terminal.from X) := hT.isIso_to (terminal.from X)
    exact (hT.ofIso (asIso (terminal.from X)).symm).hom_ext _ _

/-- Si X ne peut pas être coupé, si ses individus sont distincts et si l'un d'eux est donné,
X n'en a qu'un. -/
theorem un_seul {X : C} (h : Indivisible X) (d : Distincts X) (a : ⊤_ C ⟶ X) : IsIso a := by
  have h1 := correspondance_constante h d a (𝟙 X)
  rw [Category.comp_id] at h1
  exact ⟨terminal.from X, terminal.hom_ext _ _, h1.symm⟩

end Extensif
