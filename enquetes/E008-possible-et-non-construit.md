# E008 — Le possible de Peirce est-il le « pas encore construit » de Brouwer ?

## Question
Dans quelle mesure peut-on dire que le possible, chez Peirce, est ce qui n'est pas encore construit, au sens des intuitionnistes ? Et quel principe logique le possible met-il en défaut ?

## Statut
Statut : ouverte — confiance : faible

## Textes
- [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=Kant%E2%80%99s%20real%20definition%20implies%20that%20a%20continuous%20line%20contains%20no%20points.%20Now%20if%20we%20are%20to%20accept%20the%20common) (1903) : les places, « being mere possibles », ne sont pas des individus, et le tiers exclu ne vaut pas pour elles.
- [CP 5.448](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=318&passage=is%20general%20in%20so%20far%20as%20the%20principle%20of%20excluded%20middle%20does%20not%20apply%20to%20it%20and%20is%20vague%20in) (1905) : le **général** échappe au tiers exclu ; le **vague** échappe à la non-contradiction.
- CP 8.216 (vers 1910), cité par [Zalamea 2012, p. 40](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=40&passage=in%20this%20latter%20way%20a%20can%20be%20may%20be%20defined%20as%20that%20which%20is%20not) : un « would be » n'est pas soumis au tiers exclu, un « can be » n'est pas soumis à la non-contradiction.

## Littérature secondaire
- Zalamea relie l'échec du tiers exclu chez Peirce à la logique intuitionniste ([Zalamea 2012, p. 39](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=39&passage=of%20the%20continuum%20is%20really%20an%20intermediate%20logic%20%E2%80%93the%20intuitionistic%20logic%E2%80%93%20in%20which%20the%20principle%20of%20excluded%20middle%20does%20not)) et rapproche les continus de Peirce et de Brouwer ([Zalamea 2012, p. 51](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=51&passage=the%20law%20of%20excluded%20middle%20fails%20%28as%20in%20Peirce%E2%80%99s%20continuum%29.%20Also%2C%20Brouwer%E2%80%99s%20and%20Peirce%E2%80%99s%20continua%20are%20both)).

## Raisonnement
1. **Le rapprochement.**
   - Chez Brouwer, une proposition n'est vraie qu'une fois construite, et une suite de choix libres n'est jamais achevée.
   - Chez Peirce, un point est « indeterminate yet capable of determination » (PMSW, cité par Vargas, Zalamea 2022, p. 42-43), et le continu n'est jamais épuisé par des points marqués.
   - Dans les deux cas, ce qui n'est pas déterminé échappe au tiers exclu.
2. **Première différence : le statut du possible.** Le non-construit de Brouwer est relatif à un sujet qui construit, au fil du temps. Le possible de Peirce est réel, indépendamment de tout esprit (son réalisme scolastique).
3. **Deuxième différence : « pas encore » ou « jamais tout ».** Un énoncé de Brouwer peut passer de l'indécidé au prouvé. Les possibles du continu, chez Peirce, ne peuvent jamais être tous actualisés.
4. **Troisième différence, la plus nette : quel principe tombe.** À partir de 1905, Peirce attribue l'échec du tiers exclu au **général** (would-be), et au **possible** (can-be) l'échec de la non-contradiction. Le rapprochement avec Brouwer vaut donc pour le général, pas pour le possible. Or CP 6.168, en 1903, attribuait l'échec du tiers exclu aux points parce qu'ils sont possibles : il y a là un déplacement chez Peirce entre 1903 et 1905.
5. **Piste mathématique.**
   - La logique où tombe la non-contradiction est duale de l'intuitionniste : algèbres de co-Heyting, logique paraconsistante.
   - Son modèle type est l'algèbre des **fermés**, où une frontière appartient à la fois à une partie et à sa co-négation.
   - Cela rejoint le mot de Peirce selon lequel la frontière entre le rouge et le bleu est « half red and half blue » (Law of Mind, 1892).
   - Les algèbres bi-Heyting d'Arengas (Zalamea 2022, p. 95) combinent les deux.

## Conclusion
Provisoirement : le possible de Peirce n'est le « pas encore construit » de Brouwer que par un trait, l'indétermination. Il en diffère par son statut réel et par son caractère inépuisable. Surtout, à partir de 1905, Peirce lui fait défaire la non-contradiction et non le tiers exclu, ce qui l'oriente vers la logique duale de celle de Brouwer.

## Preuves Lean
Aucune pour l'instant. Prochaine étape : dans l'algèbre des fermés de ℝ, montrer qu'une partie et sa co-négation se rencontrent (le point frontière 0).

## Ce qui ferait réviser
- Des textes de 1906-1911 où Peirce rattache de nouveau le possible au tiers exclu.
- Une lecture de Brouwer, ou de la littérature sur le « sujet créateur », qui rendrait le non-construit indépendant du sujet.

## Historique
- 2026-12-20 : ouverte sur une question d'Aubin.
