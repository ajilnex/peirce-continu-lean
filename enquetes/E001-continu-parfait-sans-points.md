# E001 — Un continu dont toute partie a des parties a-t-il des points ?

## Question
Si l'on traduit la règle (1) du continu parfait (« every part has parts ») dans une algèbre de Boole complète de parties, peut-il exister des points, au sens de la topologie sans points ?

## Statut
Statut : close — confiance : forte

## Textes
- [CP 4.642](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1005&passage=of%20a%20perfect%20continuum%20is%20the%20absolute%20generality%20with%20which%20two%20rules%20hold%20good%2C%20first%2C%20that%20every%20part%20has%20parts) : « the absolute generality with which two rules hold good, first, that every part has parts; and second, that every sufficiently small part has the same mode of immediate connection with others as every other has ».
- [PMSW 222](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=267&passage=line%2C%20surface%2C%20or%20solid%2C%20my%20own%20theory%20nowise%20necessitates%20there%20being%20more%2C%20or%20upon%20there%20necessarily%20being%20any%20at%20all) (« Supplement », 24 mai 1908), sur les points : « my own theory nowise necessitates there being more, or upon there necessarily being any at all ».
- [PMSW 217 (note de Moore)](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=262&passage=on%2024%20May%201908%20Peirce%20abandoned%20the%20supermultitudinous%20conception%20of%20continuity) : Moore date de ce jour l'abandon du continu supermultitudinaire.
- [CP 2.339](https://rayons.kenoseme.fr/lire/Peirce1931CollectedVolumes?page=622&passage=universe%20may%20be%20continuous%2C%20so%20that%20there%20is%20no%20part%20of%20it%20of%20which%20every%20thing%20must%20be%20either%20wholly%20true%20or%20wholly%20false.) (mai 1896, manuscrit 787) : Peirce appelle déjà continu un univers dont aucune partie n'est telle que « every thing must be either wholly true or wholly false » de cette partie. Jusque-là, dit-il, on avait toujours supposé un univers fait d'individus séparés.
- [CP 3.569](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=it%20implies%20that%20the%20continuum%20is%20not%20composed%20of%20points) (16 mars 1900, lettre à la revue *Science*) : Peirce lit la règle (1) chez Kant, pour qui toute partie d'un continu a elle-même des parties. Il en tire que le continu « is not composed of points ».

## Littérature secondaire
- Johanson propose de lire le continu de Peirce comme une topologie sans points ([Johanson 2001, p. 8](https://rayons.kenoseme.fr/lire/Johanson2001Modern?page=9&passage=consequently%20Peirce%27s%20continuum%20would%20not%20be%20a%20Hausdorff%20space)). Il en tire que ce continu n'est pas séparé au sens de Hausdorff.
- Pietarinen lit dans le texte de 1896 l'annonce d'une tâche pour la logique : étudier les univers continus ([Pietarinen 2006, p. 205](https://rayons.kenoseme.fr/lire/Pietarinen2006Signs?page=216&passage=just%20as%20he%20suggested%20the%20study%20of%20continuous%20universes%20as%20the%20next%20big%20fish%20to%20be%20caught%20in%20the%20science%20of%20logic)).

## Raisonnement
1. **Parties.** On les représente par une algèbre de Boole complète B : réunion, intersection, complément.
2. **Règle (1).** Elle devient : B n'a pas d'atome (tout élément non nul a un élément strictement plus petit et non nul).
3. **Point.** Un point qui serait une *partie* est exclu d'emblée par la règle (1), puisqu'il n'a pas de parties. C'est ce que Peirce en tire en 1900 (CP 3.569). La question est donc de savoir s'il peut y avoir des points qui ne soient pas des parties. Un tel point est un morphisme de cadres B → Prop : une manière cohérente de dire, pour chaque partie, si le point y est.
4. **Le point a une plus petite partie.** Un tel morphisme choisit, pour chaque partie a, soit a soit son complément. L'intersection m de toutes les parties choisies est encore choisie, et m ≠ 0.
5. **Contradiction.** Par la règle (1), m a une partie b non nulle strictement plus petite. Le point choisit b, ce qui contredit la minimalité de m, ou bien il choisit le complément de b, qui contient m, et alors b est disjoint de m alors qu'il est contenu dans m, donc b est nul.
6. **Un texte de 1896 dit déjà la règle (1).** Représentons ce qu'on affirme de l'univers par la partie où cela vaut, comme le rouge par la région rouge. La définition de 1896 devient : pour chaque partie, on peut affirmer quelque chose qui n'y est ni entièrement vrai, ni entièrement faux. Elle est équivalente à la règle (1), que les parties obéissent ou non au tiers exclu (démontré). Un univers fait d'individus distincts n'est pas continu en ce sens (démontré).
7. **Ce que ce texte ne donne pas.** Les parties ouvertes de la ligne de l'analyse forment elles aussi un univers continu au sens de 1896 (démontré). Cette définition ne sépare donc pas Peirce de Cantor. Il faut pour cela la règle (2) ([E010](E010-mode-de-connexion.md)), ou l'impossibilité de couper ([E012](E012-cohesion.md)).

## Conclusion
Dans une algèbre de Boole complète sans atome, il n'y a aucun point. La règle (1) seule exclut les points **pourvu que les parties obéissent au tiers exclu**. E002 montre que cette condition est indispensable.

## Preuves Lean
- `PeirceLean/Parties/ContinuParfait.lean` : `pas_de_point`
- `PeirceLean/Parties/UniversContinu.lean` : `univers_continu_ssi`
- `PeirceLean/Parties/UniversContinu.lean` : `individus_univers_discret`
- `PeirceLean/Parties/UniversContinu.lean` : `droite_univers_continu`
- `PeirceLean/Parties/UniversContinu.lean` : `univers_continu_booleen_sans_point`

## Ce qui ferait réviser
- Un texte de 1908 où les parties du continu ne sont pas closes par complément, ce qui rendrait la traduction booléenne fautive. Voir E002, qui va déjà dans ce sens.
- Une autre définition du point, plus fidèle à Peirce : un point « marqué », qui interrompt la continuité.

## Historique
- 2026-12-20 : démontré dans Lean.
- 2026-12-20 : portée restreinte après E002 : le résultat tient au caractère booléen des parties autant qu'à la règle (1).
- 2026-12-23 : référence à Johanson corrigée ; les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
- 2026-12-23 : étapes 6 et 7 ajoutées, après lecture de CP 2.339 (mai 1896) ; étape 3 précisée d'après CP 3.569 (mars 1900). Correction : CP 4.642 appartient à l'addendum de la *première* curiosité de « Some Amazing Mazes ». Le fichier Lean disait la quatrième.
