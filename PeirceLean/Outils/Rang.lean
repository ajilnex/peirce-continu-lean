import Mathlib

/-!
  Outil commun : tout type d'individus peut être numéroté par des ordinaux.
  C'est une forme du théorème du bon ordre (Zermelo 1904) ; elle utilise l'axiome du choix.
-/

/-- Une numérotation injective d'un type quelconque par des ordinaux bornés. -/
theorem existe_rang (P : Type) :
    ∃ (rang : P → Ordinal.{0}) (κ : Ordinal.{0}),
      Function.Injective rang ∧ ∀ p, rang p < κ :=
  ⟨fun p => Ordinal.typein (WellOrderingRel : P → P → Prop) p,
    Ordinal.type (WellOrderingRel : P → P → Prop),
    Ordinal.typein_injective _, fun p => Ordinal.typein_lt_type _ p⟩
