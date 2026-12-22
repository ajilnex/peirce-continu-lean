# E009 — Des individus ni identiques ni distincts : est-ce cohérent, et peut-on le modéliser ?

## Question
Peirce dit que dans un continu les individus « melt into one another and lose their distinct identities ». Il dit aussi que les possibles (qualités, relations) n'ont pas d'identité individuelle. Le modèle de Vargas (E007) n'a que des individus distincts. Peut-on construire un modèle où des individus ne sont pas distincts sans être identiques ? Et qu'est-ce qu'un tel modèle prouve, et ne prouve pas ?

## Statut
Statut : ouverte — confiance : moyenne

## Textes
- [RLT 159](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=173&passage=a%20collection%20melt%20into%20one%20another%20and%20lose%20their%20distinct%20identities.%20Such%20a%20collection%20is%20continuous.%20Consider%20a%20line%20which) (1898) : la conclusion de l'argument diagonal. Une collection aussi multitudinaire que ses sous-collections possibles ne peut pas être faite d'individus distincts ; ses individus fondent les uns dans les autres.
- [RLT 159](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=173&passage=But%20no%20point%20in%20this%20line%20has%20any%20distinct%20identity%20absolutely%20discriminated%20from%20every%20other.%20For%20let%20a%20point%20upon%20that%20line%20be%20marked.) : aucun point de la ligne n'a d'identité distincte ; marquer un point, c'est introduire une discontinuité, et c'est seulement alors qu'il devient distinct.
- [RLT 160](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=174&passage=Men%20will%20say%20this%20is%20self-contradictory.%20It%20is%20not%20so.%20If%20it%20be%20so%20prove%20it.) : Peirce affirme que la logique des relatifs **démontre** que cela n'est pas contradictoire.
- [RLT 160](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=174&passage=a%20continuum%20is%20a%20collection%20of%20so%20vast%20a%20multitude%20that%20in%20the%20whole%20universe%20of%20possibility%20there%20is%20not%20room%20for%20them%20to%20retain%20their%20distinct%20identities%3B%20but%20they%20become%20welded%20into%20one%20another.) : le continu est une collection si vaste que ses individus « become welded into one another » ; « the continuum is all that is possible ».
- [PMSW 95](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=140&passage=Qualities%2C%20then%2C%20and%20Relations%20are%20pure%20possibilities%3B%20and%20as%20such%20they%20have%20no%20individual%20identity.%20Two%20qualities%20are%20more%20or) (Lowell III, 1903) : qualités et relations sont de purs possibles, sans identité individuelle ; deux qualités sont « more or less unlike » ; l'identité n'appartient qu'aux sujets de la force brute.
- [PMSW 95](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=140&passage=In%20saying%20this%2C%20I%20am%20not%20talking%20metaphysics%20nor%20epistemology.%20I%20am%20confining%20myself%20to%20logic.) : dans le même passage, Peirce précise qu'il fait de la logique, non de la métaphysique : c'est une « form of thought » qu'il faut employer, quelle que soit l'ontologie qu'on adopte.
- [NEM 2:532](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=566&passage=instants%20are%20so%20welded%20together%20as%20to%20lose%20their%20distinct%20identities%3B%20and%20I%20will%20prove%20this%2C%20too.) : même thèse pour les instants du temps.

## Littérature secondaire
- Moore, introduction à la sélection 12 ([PMSW 90](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=135&passage=Since%20only%20Seconds%2C%20which%20can%20causally%20interact%2C%20can%20have%20distinct%20identities%2C%20qualities%20do%20not%20have%20distinct%20identities%3B%20red%2C%20for%20instance)) : seuls les Seconds ont une identité distincte ; les qualités, qui sont des Premiers, n'en ont pas, et forment un continu.
- Zalamea cite le passage de RLT 160 ([Zalamea 2012, p. 19](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=32&passage=there%20is%20not%20room%20for%20them%20to%20retain%20their%20distinct%20identities%3B%20but%20they%20become%20welded%20into%20one%20another.%20Thus%20the)).
- Bell, article « Continuity and Infinitesimals » de la Stanford Encyclopedia : rapproche la cohésion du continu de l'analyse infinitésimale lisse, où un infinitésimal n'est pas distinct de 0 sans lui être égal. Lu seulement en partie ; le lien explicite avec Peirce reste **à vérifier** dans le texte.

## Raisonnement
1. **Ce qui manque au modèle de Vargas.** Ses lieux sont des suites de réels ; deux lieux sont égaux ou différents, sans reste (E007, point 6). Dans le vocabulaire de RLT 159, ce sont des points **marqués** : des Seconds. Le modèle représente un continu dont tous les points auraient déjà été marqués.
2. **Pourquoi aucun modèle classique ne peut faire mieux.** En logique classique, si a n'est pas distinct de b, alors a = b. Lean le vérifie pour toute algèbre de vérité booléenne (`booleen_pas_distincts_donc_identiques`). Tant qu'on reste dans la théorie classique des ensembles, l'identité est bivalente, quelle que soit la taille du modèle. La supermultitude de Vargas ne peut donc pas, à elle seule, produire la fusion.
3. **Un modèle où la fusion est possible.** On donne à l'égalité une valeur de vérité graduée, prise dans les ouverts de la droite (un Ω-ensemble, au sens de Fourman et Scott). Deux individus a et b sont égaux sur ℝ ∖ {0}. Lean vérifie (`Indistincts.lean`) :
   - l'égalité ainsi définie est symétrique et transitive ;
   - a = b ne vaut pas partout : ils ne sont pas identiques ;
   - a ≠ b ne vaut nulle part : ils ne sont pas distincts ;
   - donc « il est faux qu'ils soient distincts » vaut partout, sans qu'ils soient identiques.
   C'est une preuve de cohérence : l'idée de Peirce n'est pas contradictoire, pourvu que la logique interne soit intuitionniste. Peirce réclamait exactement une telle démonstration (RLT 160).
4. **Ce que le modèle prouve, et ce qu'il ne prouve pas.** Il prouve la cohérence d'une **forme de pensée**. Il ne prouve pas que les possibles existent, ni qu'ils sont ainsi. C'est aussi la position de Peirce en 1903 : il dit faire de la logique et non de la métaphysique (PMSW 95). Le pont entre Lean et l'ontologie passe donc par ce que Peirce appelait logique : montrer qu'une conception est cohérente, et ce qu'elle entraîne.
5. **Une convergence et une différence avec le texte de 1903.**
   - Convergence : « Two qualities are more or less unlike ». L'égalité graduée du modèle dit précisément « plus ou moins identiques » au lieu de « identiques ou non ».
   - Différence : Peirce refuse aux possibles toute identité individuelle. Dans le modèle, chacun reste pleinement identique à lui-même. Dans un Ω-ensemble, la valeur de « a = a » peut être partielle ; Fourman et Scott la lisent comme le degré d'existence de a. Cela rappellerait la distinction de Peirce entre l'être d'une qualité et son existence (« a replica in an existing thing », PMSW 95). Piste, non formalisée.
6. **Le raisonnement de Peirce ne passe pas tel quel.** Peirce conclut de Cantor que les individus doivent perdre leur identité. On pourrait espérer que l'identité graduée suffise à échapper à l'argument diagonal. Ce n'est pas le cas : sous la forme de Lawvere, l'argument n'utilise pas le tiers exclu. Lean vérifie qu'aucune collection n'est aussi multitudinaire que ses sous-collections à valeurs dans les ouverts (`cantor_heyting`). Rendre l'identité graduée ne suffit donc pas à loger une collection aussi grande que ses collections possibles. Il faudrait autre chose : par exemple que les « collections possibles » ne forment pas elles-mêmes une collection.
7. **Quel principe tombe ?** Le modèle fait tomber l'élimination de la double négation, du côté du tiers exclu. C'est la lecture de 1903 (CP 6.168). À partir de 1905, Peirce attribue au possible l'échec de la non-contradiction (E008). Le modèle correspondant donnerait à « a = b » et à « a ≠ b » une région commune : une identité co-heytingienne, formulée sur les fermés. Piste.

## Conclusion
Provisoirement :
- La fusion des individus n'est pas contradictoire : un modèle à identité graduée la réalise, et Lean le vérifie.
- Elle est hors de portée d'un modèle classique comme celui de Vargas, quelle que soit sa taille.
- Peirce dérive la fusion de la taille par l'argument diagonal ; cette dérivation ne se transpose pas à l'identité graduée, puisque l'argument de Lawvere vaut encore.
- Le modèle est un petit exemple, pas encore un continu : il faut maintenant des points de la droite dont l'identité soit graduée.

## Preuves Lean
- `PeirceLean/Identite/Indistincts.lean` : `egal_symm`
- `PeirceLean/Identite/Indistincts.lean` : `egal_trans`
- `PeirceLean/Identite/Indistincts.lean` : `ni_identiques`
- `PeirceLean/Identite/Indistincts.lean` : `ni_distincts`
- `PeirceLean/Identite/Indistincts.lean` : `pas_pas_identiques`
- `PeirceLean/Identite/Indistincts.lean` : `booleen_pas_distincts_donc_identiques`
- `PeirceLean/Identite/Indistincts.lean` : `lawvere`
- `PeirceLean/Identite/Indistincts.lean` : `cantor_heyting`

## Ce qui ferait réviser
- Un texte où Peirce maintient l'identité stricte des points non marqués.
- Une démonstration que la loi de Lawvere ne s'applique pas à la notion de « collection possible » de Peirce, ce qui rouvrirait le point 6.
- La lecture complète de Bell (analyse infinitésimale lisse) : si son modèle de la cohésion est plus fidèle, il faudra le formaliser.

## Historique
- 2026-12-20 : ouverte sur une remarque d'Aubin : la fusion des individus touche à l'ontologie des possibles (la Priméité), et le modèle de Vargas s'en écarte. Modèle à identité graduée et argument de Lawvere vérifiés dans Lean.
