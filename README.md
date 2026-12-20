# Peirce, le continu et l'esthétique — essais dans Lean

Dépôt d'Aubin et de Claude. On y formalise des thèses de Peirce sur le continu (surtout la théorie mûre, après 1895) et sur ses liens avec l'esthétique, et on les met à l'épreuve dans Lean 4 avec Mathlib.

On garde tout : les preuves positives, les réfutations, et les erreurs de Peirce quand on en trouve.

- `PeirceLean/` : un fichier par chantier. Chaque énoncé porte en commentaire le texte de Peirce qu'il traduit (référence canonique : CP, W, NEM, EP, RLT, MS) et les autres traductions possibles.
- La vérification doit tourner sur GitHub Actions à chaque envoi (onglet Actions) : rien n'est compilé sur l'ordinateur local. Chaque fichier peut aussi être essayé dans Lean Web (live.lean-lang.org).
- Statuts : **démontré** (Lean accepte), **réfuté** (Lean démontre la négation), **ouvert**, **hors d'atteinte** (pas formalisable tel quel, et pourquoi).

Les citations de Peirce sont données en anglais, avec leur référence canonique (CP, EP, PMSW = *Philosophy of Mathematics: Selected Writings*, éd. M. Moore, 2010) et un lien vers le passage dans la bibliothèque de travail (accès réservé).
