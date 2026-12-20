/-
  Essai n° 1 (19 décembre 2026) — vérifié dans Lean Web (Lean v4.38.0-rc2, Mathlib), aucune erreur.
  Question de la note Logseq du 13 décembre : pourquoi aucune bijection qui préserve l'ordre
  n'est-elle possible entre les fractions et les réels ?
  Contexte chez Peirce (même note, PMSW 213) : les membres « of a first-abnumerable
  collection are capable of being ranged in a linear series » ; mais cet ordre ne peut pas
  être celui des fractions.
  https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=258&passage=of%20a%20first-abnumerable%20collection%20are%20capable%20of%20being%20ranged%20in%20a%20linear%20series%2C%20and%20of%20being%20so%20described%20that
  Réponse : un isomorphisme d'ordre est d'abord une bijection ; or ℚ a le cardinal ℵ₀
  et ℝ le cardinal du continu 𝔠, et ℵ₀ < 𝔠 (Cantor).
-/
import Mathlib

example : IsEmpty (ℚ ≃o ℝ) := ⟨fun e => by
  have h := Cardinal.mk_congr e.toEquiv
  rw [Cardinal.mkRat, Cardinal.mk_real] at h
  exact Cardinal.aleph0_lt_continuum.ne h⟩
