# E002 — Les parties du continu obéissent-elles au tiers exclu ?

## Question
Faut-il représenter les parties du continu par une algèbre de Boole (tiers exclu) ou par une algèbre de Heyting (sans tiers exclu) ? Et que décide ce choix ?

## Statut
Statut : close — confiance : moyenne

## Textes
- [CP 2.339](https://rayons.kenoseme.fr/lire/Peirce1931CollectedVolumes?page=622&passage=universe%20may%20be%20continuous%2C%20so%20that%20there%20is%20no%20part%20of%20it%20of%20which%20every%20thing%20must%20be%20either%20wholly%20true%20or%20wholly%20false.) (mai 1896) : dans un univers continu, il n'y a aucune partie dont toute chose soit « either wholly true or wholly false ». Cela ne nie pas encore le tiers exclu : la même définition convient à des parties qui lui obéissent ([E001](E001-continu-parfait-sans-points.md), étape 6).
- [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=Kant%E2%80%99s%20real%20definition%20implies%20that%20a%20continuous%20line%20contains%20no%20points.%20Now%20if%20we%20are%20to%20accept%20the%20common) (1903) : « we must either say that a continuous line contains no points or we must say that the principle of excluded middle does not hold of these points ».
- [CP 5.448](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=318&passage=is%20general%20in%20so%20far%20as%20the%20principle%20of%20excluded%20middle%20does%20not%20apply%20to%20it%20and%20is%20vague%20in) (1905) : le général est ce à quoi le tiers exclu ne s'applique pas ; le vague, ce à quoi la non-contradiction ne s'applique pas.
- En 1908, la continuité est « a special kind of generality » (PMSW 225).

## Littérature secondaire
- Zalamea : la logique naturelle des modes de connexion du continu est intuitionniste ([Zalamea 2012, p. 26](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=39&passage=of%20the%20continuum%20is%20really%20an%20intermediate%20logic%20%E2%80%93the%20intuitionistic%20logic%E2%80%93%20in%20which%20the%20principle%20of%20excluded%20middle%20does%20not)). Il rapproche les continus de Peirce et de Brouwer ([Zalamea 2012, p. 38](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=51&passage=the%20law%20of%20excluded%20middle%20fails%20%28as%20in%20Peirce%E2%80%99s%20continuum%29.%20Also%2C%20Brouwer%E2%80%99s%20and%20Peirce%E2%80%99s%20continua%20are%20both)).
- Kauffman : les ouverts forment une algèbre de Heyting non booléenne ; l'échec du tiers exclu vient de la connexité ([Waal 2024, p. 292 (Kauffman)](https://rayons.kenoseme.fr/lire/Waal2024Oxford?page=329&passage=The%20collection%20of%20open%20sets%20has%20a%20logical%20structure%20%28a%20Heyting%20algebra%20%5BVickers%201989%5D%29%20that%20is%20not%20Boolean%20and%20that)).
- Johanson : le tiers exclu échoue dans le topos de l'analyse infinitésimale lisse, et c'est ce qui la fait marcher ([Johanson 2001, p. 10](https://rayons.kenoseme.fr/lire/Johanson2001Modern?page=11&passage=that%20the%20law%20of%20excluded%20middle%20does%20not%20hold%20in%20this%20topos%2C%20something%20that%20Peirce%20might%20appreciate%20since%2C%20as%20Herr%C3%B3n)).

## Raisonnement
1. **Algèbre de Heyting.** La négation d'une partie U est la plus grande partie disjointe de U. Dans les ouverts de ℝ, avec U = ]0, +∞[, on a ¬U = ]−∞, 0[, et U ∨ ¬U laisse de côté le point 0.
2. **La règle (1) tient.** Dans cette algèbre, toute partie non vide a des parties propres.
3. **Il y a pourtant des points.** « Être en 0 » respecte réunions et intersections : c'est un point.
4. **Ce qui sépare les deux cas.** Le théorème de E001 dépend donc du tiers exclu pour les parties. Avec Boole, il n'y a plus de points ; avec Heyting, il y a des points, mais pas de tiers exclu. On retrouve les deux branches du dilemme de 1903 : ou bien pas de points, ou bien des points pour lesquels le tiers exclu ne vaut pas.
5. **La connexité, cause de l'échec ?** Kauffman le dit. Il faut préciser le sens de l'implication. Si une ligne ne peut pas être coupée, le tiers exclu échoue pour l'identité de ses points : c'est démontré ([E012](E012-cohesion.md)). La réciproque est fausse : une figure faite de deux droites séparées se coupe entre les deux, et le tiers exclu y échoue quand même, au bord d'une demi-droite.

## Conclusion
Le choix entre Boole et Heyting tranche le dilemme de CP 6.168. Le choix heytingien est plus fidèle aux textes de 1903-1908. La littérature mathématique (Zalamea, Kauffman, Johanson) le confirme.

**Une différence à garder.** Chez les intuitionnistes, le tiers exclu tombe faute de construction. Chez Peirce, il tombe parce que le point est général, ou seulement possible. Voir E008, qui montre que Peirce n'attribue pas le même échec logique au possible en 1903 et en 1905.

## Preuves Lean
- `PeirceLean/Parties/Dilemme1903.lean` : `droite_toute_partie_a_des_parties`
- `PeirceLean/Parties/Dilemme1903.lean` : `la_droite_a_des_points`
- `PeirceLean/Parties/Dilemme1903.lean` : `tiers_exclu_echoue`
- `PeirceLean/Parties/ContinuParfait.lean` : `pas_de_point`
- `PeirceLean/Connexion/Cohesion.lean` : `cohesion_sans_tiers_exclu`

## Ce qui ferait réviser
- Une traduction où la règle (2) (connexion homogène) impose des parties booléennes.
- Un modèle « complet » du continu de Peirce dont les parties forment une algèbre de Boole. Le modèle de Vargas (E007) mérite examen de ce point de vue.

## Historique
- 2026-12-20 : ouverte sur une question d'Aubin, à propos de ma première traduction booléenne ; close le même jour.
- 2026-12-23 : étape 5 ajoutée (cohésion et tiers exclu) ; « exactement » retiré de l'étape 4, qui disait plus que la preuve. Pages corrigées : les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
- 2026-12-23 : le texte où Peirce justifie lui-même la mesure de la vérité par les parties ouvertes est trouvé (manuscrit 144). Il est traité dans [E014](E014-au-point-limite.md).
- 2026-12-23 : texte de mai 1896 ajouté (CP 2.339).
