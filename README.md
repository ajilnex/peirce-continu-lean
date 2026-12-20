# Peirce, le continu et l'esthétique — essais dans Lean

Dépôt d'Aubin et de Claude. On y formalise des thèses de Peirce sur le continu (surtout la théorie mûre, après 1895) et sur ses liens avec l'esthétique, et on les met à l'épreuve dans Lean 4 avec Mathlib.

On garde tout : les preuves positives, les réfutations, et les erreurs de Peirce quand on en trouve.

- `enquetes/` : **l'état des connaissances**. Une enquête par question, avec textes, raisonnement, preuves et clause de révision. Commencer par [enquetes/INDEX.md](enquetes/INDEX.md) ; la méthode est dans [enquetes/METHODE.md](enquetes/METHODE.md).
- `JOURNAL.md` : la chronologie des séances.
- `PeirceLean/` : un fichier par chantier. Chaque énoncé porte en commentaire le texte de Peirce qu'il traduit (référence canonique : CP, W, NEM, EP, RLT, MS) et les autres traductions possibles.
- À chaque envoi, GitHub Actions contrôle la forme des enquêtes (`scripts/verifier_enquetes.py`), puis vérifie toutes les preuves Lean. Rien n'est compilé sur l'ordinateur local. Chaque fichier peut aussi être essayé dans Lean Web (live.lean-lang.org).
- Statuts : **démontré** (Lean accepte), **réfuté** (Lean démontre la négation), **ouvert**, **hors d'atteinte** (pas formalisable tel quel, et pourquoi).

Les citations de Peirce sont données en anglais, avec leur référence canonique (CP, EP, PMSW = *Philosophy of Mathematics: Selected Writings*, éd. M. Moore, 2010) et un lien vers le passage dans la bibliothèque de travail (accès réservé).
