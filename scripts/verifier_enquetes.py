#!/usr/bin/env python3
"""Contrôle la forme des enquêtes : sections présentes, statut valide,
théorèmes Lean cités existants, index complet. Sort en erreur au moindre défaut."""
import re, sys, pathlib

RACINE = pathlib.Path(__file__).resolve().parent.parent
SECTIONS = ["Question", "Statut", "Textes", "Littérature secondaire", "Raisonnement",
            "Conclusion", "Preuves Lean", "Ce qui ferait réviser", "Historique"]
STATUTS = {"ouverte", "close", "rouverte", "abandonnée"}
CONFIANCES = {"forte", "moyenne", "faible"}
REF = re.compile(r"`(PeirceLean/[\w/]+\.lean)`\s*:\s*`([\w.']+)`")

def section(texte, nom):
    m = re.search(rf"^## {re.escape(nom)}\s*$(.*?)(?=^## |\Z)", texte, re.M | re.S)
    return m.group(1) if m else None

erreurs = []
fichiers = sorted((RACINE / "enquetes").glob("E[0-9][0-9][0-9]-*.md"))
index = (RACINE / "enquetes" / "INDEX.md").read_text(encoding="utf-8")
for f in fichiers:
    t = f.read_text(encoding="utf-8")
    for s in SECTIONS:
        if section(t, s) is None:
            erreurs.append(f"{f.name} : section « {s} » absente")
    st = section(t, "Statut") or ""
    m = re.search(r"Statut\s*:\s*(\S+)\s*—\s*confiance\s*:\s*(\S+)", st)
    if not m or m.group(1) not in STATUTS or m.group(2) not in CONFIANCES:
        erreurs.append(f"{f.name} : ligne de statut invalide")
    preuves = section(t, "Preuves Lean") or ""
    refs = REF.findall(preuves)
    if not refs and "aucune" not in preuves.lower():
        erreurs.append(f"{f.name} : ni théorème cité ni mention « aucune »")
    for chemin, nom in refs:
        src = RACINE / chemin
        if not src.exists():
            erreurs.append(f"{f.name} : fichier {chemin} introuvable")
            continue
        court = nom.split(".")[-1]
        if not re.search(rf"^\s*(theorem|lemma|def|abbrev|instance)\s+(\S+\.)?{re.escape(court)}(?![\w'])",
                         src.read_text(encoding="utf-8"), re.M):
            erreurs.append(f"{f.name} : théorème {nom} absent de {chemin}")
    if f.name not in index:
        erreurs.append(f"INDEX.md ne mentionne pas {f.name}")
for nom in re.findall(r"\((E\d{3}-[^)]+\.md)\)", index):
    if not (RACINE / "enquetes" / nom).exists():
        erreurs.append(f"INDEX.md renvoie à {nom}, qui n'existe pas")

if erreurs:
    print("\n".join(erreurs))
    sys.exit(1)
print(f"{len(fichiers)} enquêtes vérifiées.")
