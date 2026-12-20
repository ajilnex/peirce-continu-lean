# Peirce, le continu et l'esthétique — essais dans Lean

Dépôt d'Aubin Robert et Claude. On y formalise des thèses de Peirce sur le continu (surtout la théorie mûre, après 1895) et sur ses liens avec l'esthétique, et on les met à l'épreuve dans Lean 4 avec Mathlib.

On garde tout : les preuves positives, les réfutations, et les erreurs de Peirce quand on en trouve.

- `PeirceLean/` : un fichier par chantier. Chaque énoncé porte en commentaire le texte de Peirce qu'il traduit (référence canonique : CP, W, NEM, EP, RLT, MS) et les autres traductions possibles.
- La vérification doit tourner sur GitHub Actions à chaque envoi (onglet Actions) : rien n'est compilé sur l'ordinateur local. **En décembre 2026, Actions est bloqué sur ce compte** (problème de paiement GitHub) ; en attendant, chaque fichier est vérifié dans Lean Web (live.lean-lang.org), et le journal le dit.
- Statuts : **démontré** (Lean accepte), **réfuté** (Lean démontre la négation), **ouvert**, **hors d'atteinte** (pas formalisable tel quel, et pourquoi).
