import Mathlib

/-!
  La ligne en général. Enquête E017.

  Peirce, 1897 (CP 4.172) : « continuity and generality are two names for the same absence of
  distinction of individuals ». 1900 (CP 3.568) : « there are only so many points on the line as have
  been marked, or otherwise determined, upon it ». 1908 (PMSW 222) : sa théorie ne demande pas qu'il
  y ait des points, seulement de la place pour beaucoup, « not necessarily, I think, even an infinite
  multitude ».

  1902 (CP 6.172) : « Continuity is nothing but perfect generality of a law of relationship. » Le
  fichier `LoiGenerale.lean` traite d'une loi quelconque. Celui-ci traite de la relation « avant ».

  On ne se donne ici ni points, ni grandeurs, ni espace. Un stade est une suite de marques, rangées
  en ligne. On passe d'un stade à un autre en respectant l'ordre. Deux versions :
  - **ajouter** : on ne peut qu'ajouter des marques, et deux marques différentes le restent ;
  - **fondre** : des marques peuvent aussi se confondre.

  Un point de la ligne, à un stade donné, est une des marques de ce stade. Une qualité de la ligne
  dit, à chaque stade, de quelles marques elle vaut, et ce qui vaut d'une marque vaut encore d'elle
  à tout stade suivant.

  Cet objet est connu. Dans la version « fondre », et si l'on ajoute deux bouts, c'est l'intervalle
  générique : d'après Joyal, les ensembles simpliciaux classifient les ordres linéaires à deux bouts
  (Mac Lane et Moerdijk 1992, chapitre VIII).
-/

namespace LigneGenerale

/-- Parmi les passages d'un stade à un autre qui respectent l'ordre, lesquels sont permis. -/
def Changements := ∀ (S T : Type) [LinearOrder S] [LinearOrder T], (S →o T) → Prop

/-- On ne peut qu'ajouter des marques : deux marques différentes le restent. -/
def Ajouter : Changements := fun _ _ _ _ f => StrictMono f

/-- Des marques peuvent aussi se confondre. -/
def Fondre : Changements := fun _ _ _ _ _ => True

/-- Une qualité des points de la ligne, une fois faites les marques M. `Adm` dit quels stades sont
admis, par exemple les suites finies seulement. -/
structure Qualite (Adm : Type → Prop) (C : Changements) (M : Type) [LinearOrder M] where
  vaut : ∀ (S : Type) [LinearOrder S], (M →o S) → S → Prop
  persiste : ∀ (S T : Type) [LinearOrder S] [LinearOrder T], Adm S → Adm T →
    ∀ (i : M →o S) (f : S →o T), C M S i → C S T f →
      ∀ x, vaut S i x → vaut T (f.comp i) (f x)

/-- La qualité vaut de tout point, à tout stade où figurent les marques M. -/
def Qualite.partout {Adm : Type → Prop} {C : Changements} {M : Type} [LinearOrder M]
    (P : Qualite Adm C M) : Prop :=
  ∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, C M S i → ∀ x, P.vaut S i x

/-- Une fois faites les marques M, on ne peut pas couper la ligne : si, à tout stade et de tout
point, l'une de deux qualités vaut et jamais les deux, alors l'une des deux vaut partout. -/
def Indivisible (Adm : Type → Prop) (C : Changements) (M : Type) [LinearOrder M] : Prop :=
  ∀ P Q : Qualite Adm C M,
    (∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, C M S i →
      ∀ x, P.vaut S i x ∨ Q.vaut S i x) →
    (∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, C M S i →
      ∀ x, ¬ (P.vaut S i x ∧ Q.vaut S i x)) →
    P.partout ∨ Q.partout

/-! ### Le point général -/

/-- Le passage qui envoie une marque unique sur le point x. -/
def cas {S : Type} [LinearOrder S] (x : S) : Fin 1 →o S := ⟨fun _ => x, fun _ _ _ => le_rfl⟩

theorem cas_permis {S : Type} [LinearOrder S] (x : S) : Ajouter (Fin 1) S (cas x) :=
  fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl b)

/-- Le point général : une marque unique, dont rien n'est dit. Tout point, à tout stade, en est un
cas particulier. -/
theorem point_general {S : Type} [LinearOrder S] (x : S) :
    ∃ f : Fin 1 →o S, Ajouter (Fin 1) S f ∧ f 0 = x :=
  ⟨cas x, cas_permis x, rfl⟩

/-- Tant qu'aucune marque n'est faite, on ne peut pas couper la ligne. Ce qui vaut du point général
vaut de tous les points. Le résultat ne dépend pas de la multitude des marques admises. -/
theorem sans_marque {Adm : Type → Prop} (h1 : Adm (Fin 1)) :
    Indivisible Adm Ajouter (Fin 0) := by
  intro P Q tout _
  let i₀ : Fin 0 →o Fin 1 := ⟨fun e => e.elim0, fun e => e.elim0⟩
  have hi₀ : Ajouter (Fin 0) (Fin 1) i₀ := fun e => e.elim0
  have general : ∀ R : Qualite Adm Ajouter (Fin 0), R.vaut (Fin 1) i₀ 0 → R.partout := by
    intro R hR S _ hS i _ x
    have h := R.persiste (Fin 1) S h1 hS i₀ (cas x) hi₀ (cas_permis x) 0 hR
    have hi : (cas x).comp i₀ = i := OrderHom.ext _ _ (funext fun e => e.elim0)
    rw [hi] at h
    exact h
  rcases tout (Fin 1) h1 i₀ hi₀ 0 with h | h
  · exact Or.inl (general P h)
  · exact Or.inr (general Q h)

/-! ### Ce que fait une marque -/

/-- « Every point actually marked upon it breaks its continuity, in one sense » (CP 3.568). Si l'on
ne peut qu'ajouter des marques, la ligne se coupe en chaque marque faite. -/
theorem marquer_coupe {Adm : Type → Prop} {M : Type} [LinearOrder M] (m : M) (hM : Adm M)
    (hM' : Adm (WithBot M)) : ¬ Indivisible Adm Ajouter M := by
  intro h
  let P : Qualite Adm Ajouter M :=
    ⟨fun S _ i x => x < i m, fun S T _ _ _ _ i f _ hf x hx => hf hx⟩
  let Q : Qualite Adm Ajouter M :=
    ⟨fun S _ i x => i m ≤ x, fun S T _ _ _ _ i f _ _ x hx => f.monotone hx⟩
  rcases h P Q (fun S _ _ i _ x => lt_or_ge x (i m))
    (fun S _ _ i _ x hx => absurd hx.1 (not_lt.mpr hx.2)) with h1 | h1
  · exact lt_irrefl m (h1 M hM OrderHom.id strictMono_id m)
  · let j : M →o WithBot M := ⟨fun x => (x : WithBot M), fun _ _ hxy => WithBot.coe_le_coe.mpr hxy⟩
    have hj : Ajouter M (WithBot M) j := fun _ _ hxy => WithBot.coe_lt_coe.mpr hxy
    have h2 : j m ≤ ⊥ := h1 (WithBot M) hM' j hj ⊥
    exact absurd h2 (not_le.mpr (WithBot.bot_lt_coe m))

/-- Si des marques peuvent se confondre, aucune marque ne coupe la ligne : tous les points, à tous
les stades, pourraient n'en faire qu'un. -/
theorem fondre_indivisible {Adm : Type → Prop} (h1 : Adm (Fin 1)) (M : Type) [LinearOrder M] :
    Indivisible Adm Fondre M := by
  intro P Q tout sans
  let i₁ : M →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have reunir : ∀ (R : Qualite Adm Fondre M) (S : Type) [LinearOrder S], Adm S →
      ∀ (i : M →o S) (x : S), R.vaut S i x → R.vaut (Fin 1) i₁ 0 := by
    intro R S _ hS i x hx
    let c : S →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    have h := R.persiste S (Fin 1) hS h1 i c trivial trivial x hx
    have hi : c.comp i = i₁ := OrderHom.ext _ _ (funext fun _ => rfl)
    rw [hi] at h
    exact h
  rcases tout (Fin 1) h1 i₁ trivial 0 with h | h
  · refine Or.inl fun S _ hS i _ x => ?_
    rcases tout S hS i trivial x with h2 | h2
    · exact h2
    · exact absurd ⟨h, reunir Q S hS i x h2⟩ (sans (Fin 1) h1 i₁ trivial 0)
  · refine Or.inr fun S _ hS i _ x => ?_
    rcases tout S hS i trivial x with h2 | h2
    · exact absurd ⟨reunir P S hS i x h2, h⟩ (sans (Fin 1) h1 i₁ trivial 0)
    · exact h2

/-- On ne coupe qu'aux marques. À un stade où aucune des marques faites n'est entre x et y, deux
qualités qui coupent la ligne ne séparent pas x de y. -/
theorem coupe_aux_marques {Adm : Type → Prop} (hsub : ∀ (S : Type) (p : S → Prop), Adm S → Adm {s // p s})
    {M : Type} [LinearOrder M] (P Q : Qualite Adm Ajouter M)
    (tout : ∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, Ajouter M S i →
      ∀ x, P.vaut S i x ∨ Q.vaut S i x)
    (sans : ∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, Ajouter M S i →
      ∀ x, ¬ (P.vaut S i x ∧ Q.vaut S i x))
    {S : Type} [LinearOrder S] (hS : Adm S) (i : M →o S) (hi : Ajouter M S i) {x y : S}
    (hxy : x < y) (libre : ∀ m, i m < x ∨ y < i m) : P.vaut S i x ↔ P.vaut S i y := by
  classical
  let R := {s : S // s = x ∨ ∃ m, i m = s}
  have hR : Adm R := hsub S _ hS
  let r : R := ⟨x, Or.inl rfl⟩
  let i' : M →o R := ⟨fun m => ⟨i m, Or.inr ⟨m, rfl⟩⟩, fun _ _ h => i.monotone h⟩
  have hi' : Ajouter M R i' := fun _ _ h => hi h
  let f : R →o S := ⟨fun s => s.1, fun _ _ h => h⟩
  have hf : Ajouter R S f := fun _ _ h => h
  have hg0 : StrictMono fun s : R => if s.1 = x then y else s.1 := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    show (if a.1 = x then y else a.1) < if b.1 = x then y else b.1
    by_cases ha : a.1 = x
    · have hb : b.1 ≠ x := fun h => absurd hab' (by rw [ha, h]; exact lt_irrefl x)
      rw [ite_eq_left ha, ite_eq_right hb]
      rcases b.2 with h | ⟨m, hm⟩
      · exact absurd h hb
      · rcases libre m with h | h
        · rw [ha, ← hm] at hab'
          exact absurd h (not_lt.mpr hab'.le)
        · exact hm ▸ h
    · rw [ite_eq_right ha]
      by_cases hb : b.1 = x
      · rw [ite_eq_left hb]
        exact (hb ▸ hab').trans hxy
      · rw [ite_eq_right hb]
        exact hab'
  let g : R →o S := ⟨fun s => if s.1 = x then y else s.1, hg0.monotone⟩
  have e1 : f.comp i' = i := OrderHom.ext _ _ (funext fun _ => rfl)
  have e2 : g.comp i' = i := by
    refine OrderHom.ext _ _ (funext fun m => ?_)
    show (if i m = x then y else i m) = i m
    refine ite_eq_right fun h => ?_
    rcases libre m with h1 | h1
    · exact h1.ne h
    · exact (hxy.trans h1).ne' h
  have gr : g r = y := ite_eq_left rfl
  have versx : ∀ V : Qualite Adm Ajouter M, V.vaut R i' r → V.vaut S i x := by
    intro V hV
    have h := V.persiste R S hR hS i' f hi' hf r hV
    rw [e1] at h
    exact h
  have versy : ∀ V : Qualite Adm Ajouter M, V.vaut R i' r → V.vaut S i y := by
    intro V hV
    have h := V.persiste R S hR hS i' g hi' hg0 r hV
    rw [e2, gr] at h
    exact h
  rcases tout R hR i' hi' r with h | h
  · exact ⟨fun _ => versy P h, fun _ => versx P h⟩
  · exact ⟨fun h1 => absurd ⟨h1, versx Q h⟩ (sans S hS i hi x),
      fun h1 => absurd ⟨h1, versy Q h⟩ (sans S hS i hi y)⟩

/-! ### Les points sont les marques -/

/-- Un point désigné, une fois faites les marques M : une règle qui le donne à chaque stade, et le
suit d'un stade à l'autre. -/
structure Designe (Adm : Type → Prop) (C : Changements) (M : Type) [LinearOrder M] where
  point : ∀ (S : Type) [LinearOrder S], (M →o S) → S
  suit : ∀ (S T : Type) [LinearOrder S] [LinearOrder T], Adm S → Adm T →
    ∀ (i : M →o S) (f : S →o T), C M S i → C S T f → point T (f.comp i) = f (point S i)

/-- « there are only so many points on the line as have been marked » (CP 3.568). Un point désigné
est toujours l'une des marques faites. -/
theorem designes_sont_marques {Adm : Type → Prop} {C : Changements} {M : Type} [LinearOrder M]
    (hid : C M M OrderHom.id) (hM : Adm M) (d : Designe Adm C M) :
    ∃ m : M, ∀ (S : Type) [LinearOrder S], Adm S → ∀ i : M →o S, C M S i → d.point S i = i m :=
  ⟨d.point M OrderHom.id, fun S _ hS i hi => d.suit M S hM hS OrderHom.id i hid hi⟩

/-- Sans marque donnée, aucune règle ne désigne un point, même aux stades où il y a des marques.
Choisir un point, c'est le marquer. -/
theorem pas_de_choix (point : ∀ (S : Type) [LinearOrder S] [Nonempty S], S)
    (suit : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] [Nonempty S] [Nonempty T] (f : S →o T),
      Ajouter S T f → point T = f (point S)) : False := by
  have h0 := suit (Fin 1) (Fin 2) (cas 0) (cas_permis 0)
  have h1 := suit (Fin 1) (Fin 2) (cas 1) (cas_permis 1)
  have h2 : (0 : Fin 2) = 1 := h0.symm.trans h1
  exact absurd h2 (by decide)

/-! ### Identité, place, éclatement -/

/-- « become so distinct by the act of determination » (CP 3.568). Si l'on ne peut qu'ajouter, deux
marques différentes le restent à tout stade. -/
theorem restent_distinctes {S T : Type} [LinearOrder S] [LinearOrder T] (f : S →o T)
    (hf : Ajouter S T f) {x y : S} (h : x ≠ y) : f x ≠ f y :=
  hf.injective.ne h

/-- Si des marques peuvent se confondre, deux points ne sont jamais définitivement distincts. -/
theorem peuvent_se_fondre {S : Type} [LinearOrder S] (x y : S) :
    ∃ f : S →o Fin 1, f x = f y :=
  ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩

/-- Le stade obtenu en ajoutant, juste après chaque marque de S, une suite de marques rangées
comme N. -/
abbrev Ajout (S N : Type) := S ×ₗ WithBot N

/-- Les anciennes marques, dans le nouveau stade. -/
def ancienne (S N : Type) [LinearOrder S] [LinearOrder N] : S →o Ajout S N :=
  ⟨fun s => toLex (s, ⊥), fun _ _ hab => Prod.Lex.toLex_mono ⟨hab, le_rfl⟩⟩

/-- Les nouvelles marques placées juste après x. -/
def nouvelle {S : Type} (N : Type) [LinearOrder S] [LinearOrder N] (x : S) : N →o Ajout S N :=
  ⟨fun n => toLex (x, (n : WithBot N)), fun _ _ hab =>
    Prod.Lex.toLex_mono ⟨le_rfl, WithBot.coe_le_coe.mpr hab⟩⟩

theorem ancienne_permise (S N : Type) [LinearOrder S] [LinearOrder N] :
    Ajouter S (Ajout S N) (ancienne S N) := fun _ _ hab =>
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)

theorem nouvelle_permise {S N : Type} [LinearOrder S] [LinearOrder N] (x : S) :
    Ajouter N (Ajout S N) (nouvelle N x) := fun _ _ hab =>
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr hab⟩)

theorem nouvelle_entre {S N : Type} [LinearOrder S] [LinearOrder N] {x y : S} (hxy : x < y)
    (n : N) : ancienne S N x < nouvelle N x n ∧ nouvelle N x n < ancienne S N y :=
  ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, WithBot.bot_lt_coe n⟩),
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxy)⟩

/-- Il y a toujours de la place. Entre deux marques, on peut en ajouter autant qu'on veut et dans
l'ordre qu'on veut. Si l'on part d'une suite finie et qu'on ajoute un nombre fini de marques, on
reste dans les suites finies. -/
theorem place {S N : Type} [LinearOrder S] [LinearOrder N] {x y : S} (hxy : x < y) :
    ∃ (T : Type) (_ : LinearOrder T) (f : S →o T) (z : N →o T), Ajouter S T f ∧ Ajouter N T z ∧
      (∀ n, f x < z n ∧ z n < f y) ∧ (Finite S → Finite N → Finite T) :=
  ⟨Ajout S N, inferInstance, ancienne S N, nouvelle N x, ancienne_permise S N, nouvelle_permise x,
    nouvelle_entre hxy, fun _ _ => inferInstanceAs (Finite (S × Option N))⟩

/-- « whatever multitude of points be placed upon a line, they leave room for the same multitude
that there was room for on the line before placing any points upon it » (PMSW 214). Quelle que soit
la multitude infinie dont la ligne a la place, elle en a encore la place après l'avoir reçue. -/
theorem place_inchangee {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ) {S N : Type} [LinearOrder S]
    [LinearOrder N] (hS : Cardinal.mk S ≤ κ) (hN : Cardinal.mk N ≤ κ) {x y : S} (hxy : x < y) :
    ∃ (T : Type) (_ : LinearOrder T) (f : S →o T) (z : N →o T), Ajouter S T f ∧ Ajouter N T z ∧
      (∀ n, f x < z n ∧ z n < f y) ∧ Cardinal.mk T ≤ κ := by
  refine ⟨Ajout S N, inferInstance, ancienne S N, nouvelle N x, ancienne_permise S N,
    nouvelle_permise x, nouvelle_entre hxy, ?_⟩
  have h1 : Cardinal.mk (Ajout S N) = Cardinal.mk S * Cardinal.mk (Option N) :=
    Cardinal.mk_congr (ofLex : Ajout S N ≃ S × WithBot N)
  rw [h1, Cardinal.mk_option]
  exact Cardinal.mul_le_of_le hκ hS
    (Cardinal.add_le_of_le hκ hN (Cardinal.one_le_aleph0.trans hκ))

/-- « a whole all whose parts without any exception whatsoever conform to one general law to which
same law conform likewise all the parts of each single part » (PMSW 225). La partie comprise entre
deux marques voisines suit la loi de la ligne entière : elle reçoit autant de marques et dans
l'ordre qu'on veut, et ne contient rien d'autre. -/
theorem partie_comme_le_tout {M : Type} (N : Type) [LinearOrder M] [LinearOrder N] {a b : M}
    (hab : a < b) (voisines : ∀ m, ¬ (a < m ∧ m < b)) :
    ∃ (S : Type) (_ : LinearOrder S) (i : M →o S) (z : N →o S), Ajouter M S i ∧ Ajouter N S z ∧
      ∀ s, (i a < s ∧ s < i b) ↔ ∃ n, z n = s := by
  refine ⟨Ajout M N, inferInstance, ancienne M N, nouvelle N a, ancienne_permise M N,
    nouvelle_permise a, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    rcases Prod.Lex.lt_iff.mp h1 with h3 | ⟨h3, h4⟩
    · rcases Prod.Lex.lt_iff.mp h2 with h5 | ⟨_, h6⟩
      · exact absurd ⟨h3, h5⟩ (voisines (ofLex s).1)
      · exact absurd h6 not_lt_bot
    · obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp h4.ne'
      exact ⟨n, congrArg toLex (Prod.ext h3 hn)⟩
  · rintro ⟨n, rfl⟩
    exact nouvelle_entre hab n

/-- « what merely can be may also not be » (PMSW 215). Une fois la marque m faite, un point qui
n'est pas encore marqué peut se trouver avant m, et peut aussi se trouver après. -/
theorem possibles_contraires {M : Type} [LinearOrder M] (m : M) :
    ∃ (S : Type) (_ : LinearOrder S) (i : M →o S) (x y : S), Ajouter M S i ∧
      (∀ k, i k ≠ x) ∧ (∀ k, i k ≠ y) ∧ x < i m ∧ i m < y := by
  let i : M →o WithBot (WithTop M) :=
    ⟨fun k => ((k : WithTop M) : WithBot (WithTop M)), fun _ _ h =>
      WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)⟩
  refine ⟨WithBot (WithTop M), inferInstance, i, ⊥, ((⊤ : WithTop M) : WithBot (WithTop M)),
    fun _ _ h => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h), fun k => WithBot.coe_ne_bot,
    fun k h => WithTop.coe_ne_top (WithBot.coe_injective h), WithBot.bot_lt_coe _,
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top m)⟩

/-- Si des marques peuvent se confondre, l'identité de deux marques n'est pas tranchée : elles sont
différentes ici, et ne le sont pas pour toujours. -/
theorem identite_non_tranchee :
    ¬ ∀ (S : Type) [LinearOrder S] (x y : S), x = y ∨
      ∀ (T : Type) [LinearOrder T] (f : S →o T), Fondre S T f → f x ≠ f y := by
  intro h
  rcases h (Fin 2) 0 1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1 (Fin 1) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ trivial rfl

/-- Un point peut éclater en autant de points qu'on veut, qui n'en faisaient qu'un (RLT 160). Vu
dans l'autre sens : tous ces points se fondent en lui, et eux seuls. -/
theorem eclatement {T N : Type} [LinearOrder T] [LinearOrder N] (x : T) :
    ∃ (S : Type) (_ : LinearOrder S) (f : S →o T) (z : N →o S), Ajouter N S z ∧
      ∀ s, f s = x ↔ ∃ n, z n = s := by
  have hf : Monotone fun s : T ×ₗ N => (ofLex s).1 := by
    intro a b hab
    rcases Prod.Lex.le_iff.mp hab with h | h
    · exact h.le
    · exact h.1.le
  have hz : StrictMono fun n : N => (toLex (x, n) : T ×ₗ N) := fun a b hab =>
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hab⟩)
  refine ⟨T ×ₗ N, inferInstance, ⟨_, hf⟩, ⟨_, hz.monotone⟩, hz, fun s => ⟨fun h => ?_, ?_⟩⟩
  · have h' : (ofLex s).1 = x := h
    exact ⟨(ofLex s).2, congrArg toLex (Prod.ext h'.symm rfl)⟩
  · rintro ⟨n, rfl⟩
    rfl

/-! ### Le tiers exclu et le point général -/

/-- « The principle of excluded middle only applies to an individual » (CP 6.168). Du point en
général, « il y a un point après lui » n'est ni vrai, ni faux pour toujours : il y a des points
dont cela devient vrai. -/
theorem tiers_exclu_du_point_general {Adm : Type → Prop} :
    ∃ P : Qualite Adm Ajouter (Fin 0),
      ¬ P.vaut (Fin 1) ⟨fun e => e.elim0, fun e => e.elim0⟩ 0 ∧
      ∃ f : Fin 1 →o Fin 2, Ajouter (Fin 1) (Fin 2) f ∧
        P.vaut (Fin 2) ⟨fun e => e.elim0, fun e => e.elim0⟩ (f 0) := by
  refine ⟨⟨fun S _ _ x => ∃ y, x < y, ?_⟩, ?_, cas 0, cas_permis 0, 1, ?_⟩
  · rintro S T _ _ _ _ i f _ hf x ⟨y, hy⟩
    exact ⟨f y, hf hy⟩
  · rintro ⟨y, hy⟩
    exact absurd hy (by rw [Subsingleton.elim y 0]; exact lt_irrefl _)
  · show (0 : Fin 2) < 1
    decide

/-! ### En quel sens cette ligne est générale -/

/-- La qualité P, lue sur une ligne particulière K où les marques sont placées par j. Elle vaut
d'un point de K si elle vaut de lui à un stade fini pris sur K. -/
def Qualite.lue {M : Type} [LinearOrder M] (P : Qualite (fun S => Finite S) Ajouter M) {K : Type}
    [LinearOrder K] (j : M →o K) (x : K) : Prop :=
  ∃ (S : Type) (_ : LinearOrder S) (i : M →o S) (e : S →o K) (s : S),
    Finite S ∧ Ajouter M S i ∧ Ajouter S K e ∧ e.comp i = j ∧ e s = x ∧ P.vaut S i s

/-- Ce qui vaut de la ligne en général vaut de chaque ligne particulière, et rien d'autre ne vaut
de toutes. -/
theorem generalite {M : Type} [LinearOrder M] [Finite M]
    (P : Qualite (fun S => Finite S) Ajouter M) :
    P.partout ↔ ∀ (K : Type) [LinearOrder K] (j : M →o K), StrictMono j → ∀ x, P.lue j x := by
  constructor
  · intro h K _ j hj x
    let S := {k : K // k = x ∨ ∃ m, j m = k}
    let g : Option M → S := fun o =>
      o.elim ⟨x, Or.inl rfl⟩ fun m => ⟨j m, Or.inr ⟨m, rfl⟩⟩
    have hg : Function.Surjective g := by
      rintro ⟨k, hk⟩
      rcases hk with hk | ⟨m, hk⟩
      · exact ⟨none, Subtype.ext hk.symm⟩
      · exact ⟨some m, Subtype.ext hk⟩
    have hS : Finite S := Finite.of_surjective g hg
    let i : M →o S := ⟨fun m => ⟨j m, Or.inr ⟨m, rfl⟩⟩, fun _ _ h => j.monotone h⟩
    have hi : Ajouter M S i := fun _ _ h => hj h
    let e : S →o K := ⟨fun s => s.1, fun _ _ h => h⟩
    have he : Ajouter S K e := fun _ _ h => h
    exact ⟨S, inferInstance, i, e, ⟨x, Or.inl rfl⟩, hS, hi, he,
      OrderHom.ext _ _ (funext fun _ => rfl), rfl, h S hS i hi _⟩
  · intro h S _ hS i hi x
    obtain ⟨S', _, i', e, s, hS', hi', he, hc, hx, hv⟩ := h S i hi x
    have h1 := P.persiste S' S hS' hS i' e hi' he s hv
    rw [hc, hx] at h1
    exact h1

/-- Aucune ligne particulière n'est coupée par des qualités générales, c'est-à-dire par des
qualités qui ne nomment aucun de ses points. -/
theorem aucune_ligne_coupee (P Q : Qualite (fun S => Finite S) Ajouter (Fin 0))
    (tout : ∀ (S : Type) [LinearOrder S], Finite S → ∀ i : Fin 0 →o S, Ajouter (Fin 0) S i →
      ∀ x, P.vaut S i x ∨ Q.vaut S i x)
    (sans : ∀ (S : Type) [LinearOrder S], Finite S → ∀ i : Fin 0 →o S, Ajouter (Fin 0) S i →
      ∀ x, ¬ (P.vaut S i x ∧ Q.vaut S i x))
    (K : Type) [LinearOrder K] (j : Fin 0 →o K) : (∀ x, P.lue j x) ∨ ∀ x, Q.lue j x := by
  have hj : StrictMono j := fun e => e.elim0
  have h1 : Finite (Fin 1) := inferInstance
  rcases sans_marque (Adm := fun S => Finite S) h1 P Q tout sans with h | h
  · exact Or.inl ((generalite P).mp h K j hj)
  · exact Or.inr ((generalite Q).mp h K j hj)

end LigneGenerale
