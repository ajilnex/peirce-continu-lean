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

theorem rationnels_non_isomorphes_aux_reels : IsEmpty (ℚ ≃o ℝ) := ⟨fun e => by
  have h := Cardinal.mk_congr e.toEquiv
  rw [Cardinal.mkRat, Cardinal.mk_real] at h
  exact Cardinal.aleph0_lt_continuum.ne h⟩

/-
  Enquête E006. Peirce, addition du 24 mai 1908 (PMSW 218) : « there is a denumeral
  multitude of distinctly greater multitudes ». Dès 1897, il tient la série
  ℵ₀, 2^ℵ₀, 2^(2^ℵ₀), … pour l'échelle complète des multitudes infinies (CP 3.550).
  Dans ZFC (et donc dans Mathlib), le cardinal ℶ_ω dépasse chacun des barreaux ℶ_n :
  l'échelle de Peirce n'est pas complète. Ce qui la complète est l'axiome de remplacement.
-/
theorem echelle_de_peirce_depassee (n : ℕ) :
    Cardinal.beth n < Cardinal.beth Ordinal.omega0 :=
  Cardinal.beth_strictMono (by
    first
    | exact Ordinal.natCast_lt_omega0 n
    | exact Ordinal.nat_lt_omega0 n
    | exact Ordinal.lt_omega0.2 ⟨n, rfl⟩
    | simp)
