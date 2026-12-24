import Mathlib

/-!
  Ce qui est possible un à un l'est-il ensemble ? Enquête E022.

  En janvier 1904, Peirce écrit à E. H. Moore (NEM 3:900) : si chaque proposition d'une classe reste
  possible quoi qu'on décide des autres, toutes sont possibles à la fois. Cela vaut des faits,
  dit-il, et non d'une collection plus grande que celle des nombres entiers.

  On montre que tout dépend de la façon dont le possible passe à la limite. Sans rien supposer, le
  principe ne vaut que des classes finies. Si le possible passe à la limite des suites, il vaut des
  classes dénombrables, et d'elles seules : c'est la limite que Peirce indique. S'il passe à la
  limite de toute chaîne, il vaut toujours.
-/

open Set

namespace PossiblesEnsemble

variable {I : Type*}

/-- L'hypothèse de Peirce. `F A` veut dire : il est possible que les propositions de `A` soient
vraies. Un cas au moins est possible, et chaque proposition le reste dans tous les cas. -/
structure Possible (F : Set I → Prop) : Prop where
  un_cas : ∃ A, F A
  chacune : ∀ A, F A → ∀ i, F (insert i A)

/-- Si l'on ne suppose rien d'autre, le principe vaut des classes finies, et d'elles seules. -/
theorem fini_seulement : (∀ F : Set I → Prop, Possible F → F univ) ↔ Finite I := by
  constructor
  · intro h
    have h1 : (univ : Set I).Finite :=
      h (fun A => A.Finite) ⟨⟨∅, finite_empty⟩, fun A hA i => Set.Finite.insert i hA⟩
    exact finite_univ_iff.mp h1
  · intro hI F hF
    classical
    obtain ⟨A, hA⟩ := hF.un_cas
    have key : ∀ B : Finset I, F (A ∪ (B : Set I)) := by
      intro B
      induction B using Finset.induction_on with
      | empty =>
        rw [Finset.coe_empty, union_empty]
        exact hA
      | insert a s ha ih =>
        rw [Finset.coe_insert, union_insert]
        exact hF.chacune _ ih a
    haveI := Fintype.ofFinite I
    have h1 := key Finset.univ
    rwa [Finset.coe_univ, union_univ] at h1

/-- Le possible *passe à la limite des suites* : quand toutes les étapes d'une suite sans fin sont
possibles, ce qu'elles composent l'est aussi. -/
def PasseLesSuites (F : Set I → Prop) : Prop :=
  ∀ u : ℕ → Set I, Monotone u → (∀ n, F (u n)) → F (⋃ n, u n)

/-- On ajoute les propositions une par une, dans l'ordre que donne `e`. -/
def etapes (A : Set I) (e : ℕ → I) : ℕ → Set I
  | 0 => A
  | n + 1 => insert (e n) (etapes A e n)

/-- Si le possible passe à la limite des suites, le principe vaut des classes dénombrables, et
d'elles seules. C'est la limite que Peirce indique en 1904. -/
theorem denombrable_seulement :
    (∀ F : Set I → Prop, Possible F → PasseLesSuites F → F univ) ↔ Countable I := by
  constructor
  · intro h
    have h1 : (univ : Set I).Countable :=
      h (fun A => A.Countable) ⟨⟨∅, countable_empty⟩, fun A hA i => Set.Countable.insert i hA⟩
        (fun u _ hu => countable_iUnion hu)
    exact countable_univ_iff.mp h1
  · intro hI F hF hs
    obtain ⟨A, hA⟩ := hF.un_cas
    rcases isEmpty_or_nonempty I with h | h
    · have h1 : A = univ := eq_univ_of_forall fun x => h.elim x
      rw [← h1]
      exact hA
    · obtain ⟨e, he⟩ := exists_surjective_nat I
      have h1 : ∀ n, F (etapes A e n) := by
        intro n
        induction n with
        | zero => exact hA
        | succ n ih => exact hF.chacune _ ih (e n)
      have h2 : Monotone (etapes A e) := monotone_nat_of_le_succ fun n =>
        (subset_insert (e n) (etapes A e n) : etapes A e n ⊆ etapes A e (n + 1))
      have h3 : (⋃ n, etapes A e n) = univ := by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨n, rfl⟩ := he x
        exact mem_iUnion.mpr
          ⟨n + 1, (mem_insert (e n) (etapes A e n) : e n ∈ etapes A e (n + 1))⟩
      rw [← h3]
      exact hs _ h2 h1

/-- Si le possible passe à la limite de toute chaîne, le principe vaut de toute classe. La preuve
emploie l'axiome du choix. -/
theorem toujours {F : Set I → Prop} (hF : Possible F)
    (hc : ∀ c : Set (Set I), c.Nonempty → IsChain (· ⊆ ·) c → (∀ A ∈ c, F A) → F (⋃₀ c)) :
    F univ := by
  obtain ⟨A, hA⟩ := hF.un_cas
  obtain ⟨M, -, hM⟩ := zorn_subset_nonempty {B : Set I | F B}
    (fun c h1 h2 h3 => ⟨⋃₀ c, hc c h3 h2 (fun B hB => h1 hB),
      fun s hs => subset_sUnion_of_mem hs⟩) A hA
  have h2 : F M := hM.prop
  have h1 : M = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h4 : insert x M ⊆ M :=
      hM.2 (show insert x M ∈ {B : Set I | F B} from hF.chacune M h2 x) (subset_insert x M)
    exact h4 (mem_insert x M)
  rw [← h1]
  exact h2

/-! ### Des demandes faites à un point de la ligne -/

/-- Une demande faite à un point est *toujours encore possible* si, dans tout intervalle où l'on a
situé le point, si petit soit-il, elle peut être satisfaite, et tout autour aussi. -/
def ToujoursPossible (D : Set ℝ) : Prop := IsOpen D ∧ Dense D

/-- Des demandes toujours possibles, en multitude dénombrable, se satisfont ensemble. -/
theorem demandes_denombrables {J : Type*} [Countable J] (D : J → Set ℝ)
    (h : ∀ j, ToujoursPossible (D j)) : ∃ x, ∀ j, x ∈ D j := by
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (fun j => (h j).1) (fun j => (h j).2)).nonempty
  exact ⟨x, fun j => mem_iInter.mp hx j⟩

/-- « Être un autre point que a » est une demande toujours possible, quel que soit a. Aucun point ne
satisfait toutes ces demandes. -/
theorem jamais_toutes : (∀ a : ℝ, ToujoursPossible ({a}ᶜ : Set ℝ)) ∧
    ¬ ∃ x : ℝ, ∀ a : ℝ, x ∈ ({a}ᶜ : Set ℝ) :=
  ⟨fun a => ⟨isOpen_compl_singleton, dense_compl_singleton a⟩,
    fun ⟨x, hx⟩ => (mem_compl_iff _ _).mp (hx x) (mem_singleton x)⟩

end PossiblesEnsemble
