import Mathlib
import PeirceLean.Cadres.SansAxiome

/-!
  Toute réunion de qualités est-elle une qualité ? Enquête E021.

  En 1898, Peirce écrit que toute réunion de qualités est elle-même une qualité, que toutes ne
  peuvent pas être données ensemble, et que l'existence vient de là (NEM 4:135). Quelques pages plus
  tôt, il refuse que deux contraires se confondent (NEM 4:132).

  On montre que ce refus suffit à rendre toutes les réunions impossibles à donner ensemble
  (`SansAxiome.reunion_sans_qualite`). On construit ensuite un monde de qualités où l'on ne fait pas
  ce refus, et où toute réunion positive a sa qualité.
-/

open Encodable

namespace Reunions

/-! ### Des réponses où le oui et le non ne s'excluent pas -/

/-- Une réponse dit ce qu'il y a pour le oui, et ce qu'il y a pour le non. Les deux peuvent manquer,
et les deux peuvent être là. -/
@[ext] structure Reponse where
  oui : Prop
  non : Prop

/-- La réponse contraire échange le oui et le non. -/
def Reponse.contraire (r : Reponse) : Reponse := ⟨r.non, r.oui⟩

/-- Une réponse est sa propre contraire quand elle n'est ni oui ni non, ou quand elle est l'un et
l'autre. Il n'y a pas d'autre cas. -/
theorem Reponse.propre_contraire (r : Reponse) :
    r.contraire = r ↔ (¬ r.oui ∧ ¬ r.non) ∨ (r.oui ∧ r.non) := by
  constructor
  · intro h
    have h1 : r.non = r.oui := congrArg Reponse.oui h
    by_cases h2 : r.oui
    · exact Or.inr ⟨h2, h1 ▸ h2⟩
    · exact Or.inl ⟨h2, h1 ▸ h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Reponse.ext (propext ⟨fun h => absurd h h2, fun h => absurd h h1⟩)
        (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
    · exact Reponse.ext (propext ⟨fun _ => h1, fun _ => h2⟩) (propext ⟨fun _ => h2, fun _ => h1⟩)

/-! ### Un monde de qualités

Une qualité est ici un ensemble de traits. Un trait est un numéro. Il peut coder un signe et une
liste finie d'autres traits. Rien ne dit qu'un trait manque : on ne parle que de traits présents. -/

/-- Une qualité est faite de traits. -/
abbrev Qualite := Set ℕ

/-- Une condition sur les qualités est *positive* si elle se reconnaît à un nombre fini de traits
présents. Un trait de plus ne la fait donc jamais perdre. -/
def Positive (C : Qualite → Prop) : Prop :=
  ∀ x, C x ↔ ∃ F : Finset ℕ, (F : Set ℕ) ⊆ x ∧ C (F : Set ℕ)

/-- La qualité x entre-t-elle dans la réunion dont q est la qualité ? -/
def tient (q x : Qualite) : Reponse where
  oui := ∃ F : Finset ℕ, (F : Set ℕ) ⊆ x ∧ encode (true, F) ∈ q
  non := ∃ F : Finset ℕ, (F : Set ℕ) ⊆ x ∧ encode (false, F) ∈ q

/-- La qualité d'une réunion : elle a pour traits les listes finies qui suffisent au oui, et celles
qui suffisent au non. -/
def qualite (C : Qualite → Reponse) : Qualite :=
  {n | ∃ F : Finset ℕ, (n = encode (true, F) ∧ (C F).oui) ∨ (n = encode (false, F) ∧ (C F).non)}

theorem trait_oui (C : Qualite → Reponse) (F : Finset ℕ) :
    encode (true, F) ∈ qualite C ↔ (C F).oui := by
  constructor
  · rintro ⟨G, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
    · have h3 : F = G := congrArg Prod.snd (encode_injective h1)
      rw [h3]
      exact h2
    · have h3 : true = false := congrArg Prod.fst (encode_injective h1)
      exact absurd h3 (by decide)
  · exact fun h => ⟨F, Or.inl ⟨rfl, h⟩⟩

theorem trait_non (C : Qualite → Reponse) (F : Finset ℕ) :
    encode (false, F) ∈ qualite C ↔ (C F).non := by
  constructor
  · rintro ⟨G, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · have h3 : false = true := congrArg Prod.fst (encode_injective h1)
      exact absurd h3 (by decide)
    · have h3 : F = G := congrArg Prod.snd (encode_injective h1)
      rw [h3]
      exact h2
  · exact fun h => ⟨F, Or.inr ⟨rfl, h⟩⟩

/-- Une réunion est positive quand son oui et son non le sont. -/
def ReunionPositive (C : Qualite → Reponse) : Prop :=
  Positive (fun x => (C x).oui) ∧ Positive (fun x => (C x).non)

/-- Dans ce monde, toute réunion positive de qualités a sa qualité. -/
theorem toute_reunion_positive {C : Qualite → Reponse} (hC : ReunionPositive C) (x : Qualite) :
    tient (qualite C) x = C x := by
  refine Reponse.ext (propext ?_) (propext ?_)
  · refine Iff.trans ?_ (hC.1 x).symm
    exact exists_congr fun F => and_congr_right fun _ => trait_oui C F
  · refine Iff.trans ?_ (hC.2 x).symm
    exact exists_congr fun F => and_congr_right fun _ => trait_non C F

/-- Deux réunions positives différentes ont des qualités différentes. -/
theorem qualites_differentes {C D : Qualite → Reponse} (hC : ReunionPositive C)
    (hD : ReunionPositive D) (h : qualite C = qualite D) : C = D := by
  funext x
  rw [← toute_reunion_positive hC x, h, toute_reunion_positive hD x]

/-- La réunion dont chaque réponse est la contraire de celle que la qualité donne sur elle-même.
C'est la réunion de Russell. Elle est positive, parce que la contraire échange deux conditions
positives au lieu de nier. -/
theorem russell_positive : ReunionPositive fun x => (tient x x).contraire := by
  have key : ∀ s : Bool, Positive fun x : Qualite =>
      ∃ F : Finset ℕ, (F : Set ℕ) ⊆ x ∧ encode (s, F) ∈ x := by
    intro s x
    constructor
    · rintro ⟨F, h1, h2⟩
      refine ⟨insert (encode (s, F)) F, ?_, F, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset h2 h1
      · rw [Finset.coe_insert]
        exact Set.subset_insert _ _
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · rintro ⟨G, h1, F, h2, h3⟩
      exact ⟨F, h2.trans h1, h1 h3⟩
  exact ⟨key false, key true⟩

/-- Il y a donc dans ce monde une réponse qui est sa propre contraire. -/
theorem contraires_confondus : ∃ q : Qualite, (tient q q).contraire = tient q q :=
  ⟨qualite fun x => (tient x x).contraire, (toute_reunion_positive russell_positive _).symm⟩

/-- Dès qu'on interdit cela, il manque une qualité à une réunion positive. Le refus d'identifier
les contraires et l'impossibilité de tout donner ensemble vont donc du même pas. -/
theorem refus_et_manque {Q : Type*} (tient : Q → Q → Reponse)
    (h : ∀ q, (tient q q).contraire ≠ tient q q) :
    ∃ C : Q → Reponse, ∀ q, ¬ ∀ x, tient q x = C x :=
  ⟨fun x => (tient x x).contraire, fun q hq => h q (hq q).symm⟩

/-- Si l'on admet toutes les façons de répondre, sans condition, deux réponses différentes suffisent
pour qu'il manque une qualité, même quand les contraires se confondent. -/
theorem sans_condition {Q R : Type*} {a b : R} (hab : a ≠ b) (q : Q → Q → R) :
    ∃ C : Q → R, ∀ x, q x ≠ C := by
  classical
  refine ⟨fun x => if q x x = a then b else a, fun x hx => ?_⟩
  have h : q x x = if q x x = a then b else a := congrFun hx x
  split_ifs at h with h1
  · exact hab (h1.symm.trans h)
  · exact h1 h

/-- L'argument de multitude de Peirce (NEM 4:135). Si chaque réunion de dimensions donnait une
dimension nouvelle, et des réunions différentes des dimensions différentes, aucune multitude ne
contiendrait toutes les dimensions. C'est le théorème de Cantor. -/
theorem dimensions_inepuisables {D : Type*} (nouvelle : Set D → D) :
    ¬ Function.Injective nouvelle :=
  Function.cantor_injective nouvelle

/-! ### Un continu de dimensions

« There is no such thing as a continuum of dimensions. It is impossible » (NEM 4:135). Peirce ne dit
pas pourquoi. On propose une raison. Une *dimension* est ici ce qui peut varier pendant que tout le
reste demeure. Un état donne un degré à chaque dimension. Si les dimensions forment un continu, des
dimensions voisines y ont des degrés voisins. -/

section Dimensions

variable {D : Type*} [TopologicalSpace D]

/-- Dans un continu de dimensions, aucune ne varie seule : deux états qui s'accordent sur toutes les
autres s'accordent aussi sur elle. -/
theorem aucune_ne_varie_seule [ConnectedSpace D] [Nontrivial D] [T1Space D] (d : D)
    {f g : D → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, x ≠ d → f x = g x) :
    f = g :=
  Continuous.ext_on (dense_compl_singleton d) hf hg fun x hx => h x hx

/-- Toutes les dimensions peuvent varier seules exactement quand aucune n'a de voisine. -/
theorem varient_seules_ssi_sans_voisine :
    (∀ d : D, ∃ f g : D → ℝ, Continuous f ∧ Continuous g ∧ (∀ x, x ≠ d → f x = g x) ∧
      f d ≠ g d) ↔ DiscreteTopology D := by
  constructor
  · intro h
    rw [discreteTopology_iff_isOpen_singleton]
    intro d
    obtain ⟨f, g, hf, hg, h1, h2⟩ := h d
    have h3 : ({d} : Set D) = {x | f x = g x}ᶜ := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rw [hx]
        exact h2
      · intro hx
        by_contra h4
        exact hx (h1 x h4)
    rw [h3]
    exact (isClosed_eq hf hg).isOpen_compl
  · intro h d
    classical
    refine ⟨fun x => if x = d then 1 else 0, fun _ => 0, continuous_of_discreteTopology,
      continuous_const, fun x hx => ?_, ?_⟩
    · simp [hx]
    · simp

/-- Un choix fini de dimensions les rend indépendantes les unes des autres : on peut leur donner les
degrés qu'on veut, et toutes les autres suivent. -/
theorem un_choix_les_separe [T4Space D] {F : Set D} (hF : F.Finite) (c : D → ℝ) :
    ∃ f : D → ℝ, Continuous f ∧ ∀ x ∈ F, f x = c x := by
  haveI := hF.to_subtype
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hF.isClosed
    (⟨fun x : F => c x, continuous_of_discreteTopology⟩ : C(F, ℝ))
  exact ⟨f, f.continuous, fun x hx => congrArg (fun k : C(F, ℝ) => k ⟨x, hx⟩) hf⟩

end Dimensions

/-! ### L'existence, comme choix qui écarte -/

variable {Q : Type*}

/-- Un *existant* est une famille de qualités compatibles deux à deux, à laquelle on ne peut plus
rien ajouter. Elle écarte donc toutes les autres. -/
def Existant (compatible : Q → Q → Prop) (E : Set Q) : Prop :=
  Maximal (fun F : Set Q => F.Pairwise compatible) E

/-- Toute famille de qualités compatibles se complète en un existant. La preuve choisit
arbitrairement : elle emploie l'axiome du choix. -/
theorem completer (compatible : Q → Q → Prop) {F : Set Q} (hF : F.Pairwise compatible) :
    ∃ E, F ⊆ E ∧ Existant compatible E := by
  obtain ⟨E, h1, h2⟩ := zorn_subset_nonempty {F : Set Q | F.Pairwise compatible}
    (fun c hc hchain _ => ⟨⋃₀ c, by
      rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩ hxy
      rcases hchain.total hA hB with h | h
      · exact hc hB (h hx) hy hxy
      · exact hc hA hx (h hy) hxy, fun s hs => Set.subset_sUnion_of_mem hs⟩) F hF
  exact ⟨E, h1, h2⟩

/-- « Individual existence depends upon the circumstance that not all that is possible is possible
in conjunction » (NEM 4:135). Si tout est compatible, il n'y a qu'un existant, et c'est le tout.
Sinon il y en a plusieurs. -/
theorem existence_ssi {compatible : Q → Q → Prop} :
    (∃! E, Existant compatible E) ↔ ∀ x y, x ≠ y → compatible x y := by
  constructor
  · rintro ⟨E, -, hE⟩ x y hxy
    obtain ⟨A, hA, hA'⟩ := completer compatible (Set.pairwise_singleton x compatible)
    obtain ⟨B, hB, hB'⟩ := completer compatible (Set.pairwise_singleton y compatible)
    have h1 : x ∈ E := hE A hA' ▸ hA (Set.mem_singleton x)
    have h2 : y ∈ E := hE B hB' ▸ hB (Set.mem_singleton y)
    have h3 : E.Pairwise compatible := hE A hA' ▸ hA'.prop
    exact h3 h1 h2 hxy
  · intro h
    refine ⟨Set.univ, ⟨fun x _ y _ hxy => h x y hxy, fun F _ _ => Set.subset_univ F⟩, ?_⟩
    intro E hE
    exact Set.Subset.antisymm (Set.subset_univ E)
      (hE.2 (fun x _ y _ hxy => h x y hxy) (Set.subset_univ E))

end Reunions
