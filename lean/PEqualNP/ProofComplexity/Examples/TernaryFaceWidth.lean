import Mathlib
import PEqualNP.ProofComplexity.Helpers.Resolution

namespace TernaryFaceResolution
open PEqualNP.ProofComplexity
abbrev Var := Nat × Fin 3
abbrev Cl := Clause Var
abbrev Edges := List (Nat × Nat)
def positive (v : Nat) : Cl := {((v,0),true),((v,1),true),((v,2),true)}
def negative (u v : Nat) (c : Fin 3) : Cl := {((u,c),false),((v,c),false)}
def formula (n : Nat) (edges : Edges) : Set Cl := {C |
  (∃ v < n, C = positive v) ∨ ∃ u v c, (u,v) ∈ edges ∧ C = negative u v c}
def bounded (w : Nat) (π : List Cl) := ∀ C ∈ π, C.card ≤ w

/-- Below width three every usable axiom consists solely of negative literals.
    No two such clauses admit an inference, since resolution needs a positive pivot. -/
theorem no_two {n edges π} (h : IsDerivation (formula n edges) π) (bound : bounded 2 π) :
    ∀ C ∈ π, C.Nonempty ∧ ∀ x : Var, (x,true) ∉ C := by
  induction h with
  | nil => simp
  | @ax old C _ ax ih =>
    have prior := ih (fun K hm => bound K (List.mem_cons_of_mem _ hm))
    intro K mem
    rcases List.mem_cons.mp mem with rfl | oldmem
    · rcases ax with ⟨v,_,rfl⟩ | ⟨u,v,c,_,rfl⟩
      · have impossible := bound (positive v) (by simp)
        simp [positive] at impossible
      · simp [negative]
    · exact prior K oldmem
  | @res old C D R _ hc hd step ih =>
    obtain ⟨p,hp,_,_⟩ := step
    exact False.elim ((ih (fun K hm => bound K (List.mem_cons_of_mem _ hm)) C hc).2 p hp)

theorem width_lower (n : Nat) (edges : Edges) {π : List Cl} (refute : IsRefutation (formula n edges) π) :
    ¬ bounded 2 π := fun h => Finset.not_nonempty_empty (no_two refute.1 h ∅ refute.2).1

inductive Step where
  | pos : Nat → Step
  | edge : Nat → Fin 3 → Step
  | res : Nat → Nat → Var → Step

def compute (n : Nat) (edges : Edges) (π : List Cl) : Step → Option Cl
  | .pos v => if v<n then some (positive v) else none
  | .edge i c => (edges[i]?).map (fun p => negative p.1 p.2 c)
  | .res i j p => do
    let C ← π[i]?
    let D ← π[j]?
    if (p,true) ∈ C ∧ (p,false) ∈ D then
      return C.erase (p,true) ∪ D.erase (p,false)
    else none

theorem compute_sound {n edges π s C} (h : compute n edges π s = some C)
    (old : IsDerivation (formula n edges) π) : IsDerivation (formula n edges) (C::π) := by
  cases s with
  | pos v =>
    by_cases hv : v<n <;> simp [compute,hv] at h
    subst C
    exact .ax old (Or.inl ⟨v,hv,rfl⟩)
  | edge i c =>
    cases eq : edges[i]? with
    | none => simp [compute,eq] at h
    | some p =>
      simp [compute,eq] at h
      subst C
      exact .ax old (Or.inr ⟨p.1,p.2,c,List.mem_of_getElem? eq,rfl⟩)
  | res i j p =>
    cases left : π[i]? with
    | none => simp [compute,left] at h
    | some A =>
      cases right : π[j]? with
      | none => simp [compute,left,right] at h
      | some B =>
        by_cases ok : (p,true) ∈ A ∧ (p,false) ∈ B <;> simp [compute,left,right,ok] at h
        exact .res old (List.mem_of_getElem? left) (List.mem_of_getElem? right) ⟨p,ok.1,ok.2,h.symm⟩

def check (n : Nat) (edges : Edges) (w : Nat) (π : List Cl) : List Step → Bool
  | [] => π.head? == some ∅
  | s::ss => match compute n edges π s with
    | none => false
    | some C => decide (C.card ≤ w) && check n edges w (C::π) ss

theorem sound {n edges w π ss} (ok : check n edges w π ss = true)
    (old : IsDerivation (formula n edges) π) (size : bounded w π) :
    ∃ out, IsRefutation (formula n edges) out ∧ bounded w out ∧ out.length=π.length+ss.length := by
  induction ss generalizing π with
  | nil =>
    refine ⟨π,⟨old,?_⟩,size,by simp⟩
    cases π with
    | nil => simp [check] at ok
    | cons C cs =>
      have eq : C = ∅ := by simpa [check] using ok
      exact List.mem_cons.mpr (Or.inl eq.symm)
  | cons s ss ih =>
    cases eq : compute n edges π s with
    | none => simp [check,eq] at ok
    | some C =>
      simp only [check,eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      have next : bounded w (C::π) := by
        intro D mem
        rcases List.mem_cons.mp mem with rfl | hm
        · exact ok.1
        · exact size D hm
      obtain ⟨out,proof,bound,len⟩ := ih ok.2 (compute_sound eq old) next
      exact ⟨out,proof,bound,by simpa using len.trans (by simp; omega)⟩


theorem unsat_of_refutation {n edges π} (r : IsRefutation (formula n edges) π) :
    ¬ Satisfiable (formula n edges) := by
  rintro ⟨a,ha⟩
  obtain ⟨l,hl,_⟩ := Helpers.derivation_sound a r.1 ha ∅ r.2
  exact Finset.notMem_empty l hl

theorem sat_of_coloring {n edges} (color : Nat → Fin 3)
    (ok : edges.all (fun p => decide (color p.1 ≠ color p.2)) = true) :
    Satisfiable (formula n edges) := by
  refine ⟨fun x => decide (color x.1 = x.2),?_⟩
  rintro K (⟨v,_,rfl⟩ | ⟨u,v,c,h,rfl⟩)
  · refine ⟨((v,color v),true),?_,by simp⟩
    generalize color v = i
    fin_cases i <;> simp [positive]
  · have diff : color u ≠ color v := of_decide_eq_true (List.all_eq_true.mp ok (u,v) h)
    by_cases hu : color u = c
    · have hv : color v ≠ c := fun eq => diff (hu.trans eq.symm)
      exact ⟨((v,c),false),by simp [negative],by simp [hv]⟩
    · exact ⟨((u,c),false),by simp [negative],by simp [hu]⟩

theorem coloring_iff {n edges} (valid : ∀ e ∈ edges, e.1<n ∧ e.2<n) :
    Satisfiable (formula n edges) ↔ ∃ col : Nat → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    have pick (v : Nat) (hv : v<n) : ∃ c : Fin 3, a (v,c) = true := by
      obtain ⟨l,hl,hval⟩ := ha _ (Or.inl ⟨v,hv,rfl⟩)
      simp only [positive,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨0,hval⟩
      · exact ⟨1,hval⟩
      · exact ⟨2,hval⟩
    let col := fun v => if hv : v<n then (pick v hv).choose else 0
    have chosen v (hv : v<n) : a (v,col v) = true := by
      simpa [col,hv] using (pick v hv).choose_spec
    refine ⟨col,?_⟩
    rintro ⟨u,v⟩ h eq
    obtain ⟨hu,hv⟩ := valid (u,v) h
    have f := chosen u hu
    have g := chosen v hv
    change col u = col v at eq
    rw [← eq] at g
    obtain ⟨l,hl,wrong⟩ := ha _ (Or.inr ⟨u,v,col u,h,rfl⟩)
    simp only [negative,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Bool.noConfusion (f.symm.trans wrong)
    · exact Bool.noConfusion (g.symm.trans wrong)
  · rintro ⟨col,h⟩
    exact sat_of_coloring col (List.all_eq_true.mpr (fun e he => decide_eq_true (h e he)))

end TernaryFaceResolution

namespace TernaryFaceResolution.Checked
open PEqualNP.ProofComplexity
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def smallNoEdges : Edges := [(0,1),(0,13),(0,35),(1,31),(1,33),(1,39),(5,13),(5,35),(5,36),(5,37),(5,43),(5,48),(6,24),(6,43),(6,48),(7,8),(7,9),(7,10),(8,10),(8,20),(9,10),(9,47),(9,63),(12,36),(12,37),(12,47),(12,63),(13,35),(14,31),(14,33),(14,58),(14,61),(15,51),(15,53),(15,58),(15,61),(16,17),(16,51),(16,53),(17,18),(17,62),(18,19),(18,62),(19,22),(19,24),(19,25),(19,62),(20,22),(20,25),(22,25),(24,40),(24,60),(31,33),(36,37),(39,40),(39,60),(40,60),(43,48),(47,63),(51,53),(58,61)]
private def smallNoTrace : List Step := [.pos 7,.edge 15 0,.res 1 0 (7,0),.edge 16 1,.res 1 0 (7,1),.pos 10,.edge 18 0,.res 1 0 (10,0),.edge 20 1,.res 1 0 (10,1),.edge 17 2,.res 6 0 (7,2),.res 2 0 (10,2),.pos 9,.res 0 1 (9,1),.edge 16 2,.res 13 0 (7,2),.edge 20 2,.res 10 0 (10,2),.edge 17 1,.res 3 0 (7,1),.res 2 0 (10,1),.res 7 0 (9,2),.edge 16 0,.edge 21 0,.res 2 0 (9,0),.edge 20 0,.edge 22 0,.res 5 0 (9,0),.edge 15 1,.res 29 0 (7,1),.res 0 7 (7,0),.edge 18 1,.res 27 0 (10,1),.res 0 7 (10,0),.res 3 24 (7,2),.res 1 0 (10,2),.res 23 0 (9,0),.res 7 22 (7,2),.res 5 21 (10,2),.edge 17 0,.res 2 0 (7,0),.res 2 0 (10,0),.res 5 0 (9,2),.edge 21 1,.res 1 0 (9,1),.edge 22 1,.res 3 0 (9,1),.edge 15 2,.res 48 0 (7,2),.res 0 26 (7,0),.edge 18 2,.res 46 0 (10,2),.res 0 26 (10,0),.res 3 34 (7,1),.res 1 0 (10,1),.res 42 0 (9,0),.res 7 53 (7,1),.res 5 49 (10,1),.res 1 18 (7,0),.res 1 0 (10,0),.res 4 0 (9,1),.edge 21 2,.res 1 0 (9,2),.edge 22 2,.res 3 0 (9,2),.pos 13,.edge 1 0,.res 1 0 (13,0),.edge 6 1,.res 1 0 (13,1),.pos 35,.edge 2 0,.res 1 0 (35,0),.edge 7 1,.res 1 0 (35,1),.edge 27 2,.res 6 0 (13,2),.res 2 0 (35,2),.pos 5,.res 0 1 (5,1),.edge 6 2,.res 13 0 (13,2),.edge 7 2,.res 10 0 (35,2),.edge 27 1,.res 3 0 (13,1),.res 2 0 (35,1),.res 7 0 (5,2),.edge 7 0,.edge 6 0,.edge 8 0,.res 3 0 (5,0),.edge 11 0,.res 5 0 (5,0),.edge 9 0,.res 7 0 (5,0),.edge 10 0,.res 9 0 (5,0),.edge 1 1,.res 33 0 (13,1),.res 0 10 (13,0),.edge 2 1,.res 31 0 (35,1),.res 0 14 (35,0),.res 3 28 (13,2),.res 1 0 (35,2),.res 27 0 (5,0),.res 7 26 (13,2),.res 5 25 (35,2),.edge 27 0,.res 2 0 (13,0),.res 2 0 (35,0),.res 5 0 (5,2),.edge 8 1,.res 1 0 (5,1),.edge 11 1,.res 3 0 (5,1),.edge 9 1,.res 5 0 (5,1),.edge 10 1,.res 7 0 (5,1),.edge 1 2,.res 56 0 (13,2),.res 0 33 (13,0),.edge 2 2,.res 54 0 (35,2),.res 0 37 (35,0),.res 3 42 (13,1),.res 1 0 (35,1),.res 50 0 (5,0),.res 7 61 (13,1),.res 5 57 (35,1),.res 1 22 (13,0),.res 1 0 (35,0),.res 4 0 (5,1),.edge 8 2,.res 1 0 (5,2),.edge 11 2,.res 3 0 (5,2),.edge 9 2,.res 5 0 (5,2),.edge 10 2,.res 7 0 (5,2),.pos 18,.edge 39 0,.res 1 0 (18,0),.edge 41 1,.res 1 0 (18,1),.pos 62,.edge 40 0,.res 1 0 (62,0),.edge 46 1,.res 1 0 (62,1),.edge 42 2,.res 6 0 (18,2),.res 2 0 (62,2),.pos 19,.res 0 1 (19,1),.edge 41 2,.res 13 0 (18,2),.edge 46 2,.res 10 0 (62,2),.edge 42 1,.res 3 0 (18,1),.res 2 0 (62,1),.res 7 0 (19,2),.edge 41 0,.edge 43 0,.res 2 0 (19,0),.edge 45 0,.res 4 0 (19,0),.edge 46 0,.edge 44 0,.res 7 0 (19,0),.edge 39 1,.res 31 0 (18,1),.res 0 9 (18,0),.edge 40 1,.res 29 0 (62,1),.res 0 7 (62,0),.res 3 26 (18,2),.res 1 0 (62,2),.res 25 0 (19,0),.res 7 24 (18,2),.res 5 23 (62,2),.edge 42 0,.res 2 0 (18,0),.res 2 0 (62,0),.res 5 0 (19,2),.edge 43 1,.res 1 0 (19,1),.edge 45 1,.res 3 0 (19,1),.edge 44 1,.res 5 0 (19,1),.edge 39 2,.res 52 0 (18,2),.res 0 30 (18,0),.edge 40 2,.res 50 0 (62,2),.res 0 28 (62,0),.res 3 38 (18,1),.res 1 0 (62,1),.res 46 0 (19,0),.res 7 57 (18,1),.res 5 53 (62,1),.res 1 20 (18,0),.res 1 0 (62,0),.res 4 0 (19,1),.edge 43 2,.res 1 0 (19,2),.edge 45 2,.res 3 0 (19,2),.edge 44 2,.res 5 0 (19,2),.pos 22,.res 0 47 (22,0),.edge 47 1,.res 1 0 (22,1),.pos 25,.res 0 49 (25,0),.edge 48 1,.res 1 0 (25,1),.edge 49 2,.res 5 0 (22,2),.res 2 0 (25,2),.pos 20,.res 0 1 (20,1),.edge 47 2,.res 12 0 (22,2),.edge 48 2,.res 10 0 (25,2),.edge 49 1,.res 3 0 (22,1),.res 2 0 (25,1),.res 7 0 (20,2),.edge 19 0,.res 1 0 (20,0),.edge 47 0,.edge 48 0,.res 24 49 (22,1),.res 0 2 (22,0),.res 22 49 (25,1),.res 0 3 (25,0),.res 2 20 (22,2),.res 1 0 (25,2),.res 19 0 (20,0),.res 6 18 (22,2),.res 5 17 (25,2),.edge 49 0,.res 2 0 (22,0),.res 2 0 (25,0),.res 5 0 (20,2),.edge 19 1,.res 1 0 (20,1),.res 39 44 (22,2),.res 0 17 (22,0),.res 37 44 (25,2),.res 0 18 (25,0),.res 2 26 (22,1),.res 1 0 (25,1),.res 34 0 (20,0),.res 6 44 (22,1),.res 5 41 (25,1),.res 1 14 (22,0),.res 1 0 (25,0),.res 4 0 (20,1),.edge 19 2,.res 1 0 (20,2),.pos 31,.edge 3 0,.res 1 0 (31,0),.edge 28 1,.res 1 0 (31,1),.pos 33,.edge 4 0,.res 1 0 (33,0),.edge 29 1,.res 1 0 (33,1),.edge 52 2,.res 6 0 (31,2),.res 2 0 (33,2),.pos 14,.res 0 1 (14,1),.edge 28 2,.res 13 0 (31,2),.edge 29 2,.res 10 0 (33,2),.edge 52 1,.res 3 0 (31,1),.res 2 0 (33,1),.res 7 0 (14,2),.edge 28 0,.edge 30 0,.res 2 0 (14,0),.edge 31 0,.res 4 0 (14,0),.edge 29 0,.edge 3 1,.res 29 0 (31,1),.res 0 7 (31,0),.edge 4 1,.res 27 0 (33,1),.res 0 5 (33,0),.res 3 24 (31,2),.res 1 0 (33,2),.res 23 0 (14,0),.res 7 22 (31,2),.res 5 21 (33,2),.edge 52 0,.res 2 0 (31,0),.res 2 0 (33,0),.res 5 0 (14,2),.edge 30 1,.res 1 0 (14,1),.edge 31 1,.res 3 0 (14,1),.edge 3 2,.res 48 0 (31,2),.res 0 26 (31,0),.edge 4 2,.res 46 0 (33,2),.res 0 24 (33,0),.res 3 34 (31,1),.res 1 0 (33,1),.res 42 0 (14,0),.res 7 53 (31,1),.res 5 49 (33,1),.res 1 18 (31,0),.res 1 0 (33,0),.res 4 0 (14,1),.edge 30 2,.res 1 0 (14,2),.edge 31 2,.res 3 0 (14,2),.pos 36,.res 0 244 (36,0),.edge 23 1,.res 1 0 (36,1),.pos 37,.res 0 244 (37,0),.edge 24 1,.res 1 0 (37,1),.edge 53 2,.res 5 0 (36,2),.res 2 0 (37,2),.pos 12,.res 0 1 (12,1),.edge 23 2,.res 12 0 (36,2),.edge 24 2,.res 10 0 (37,2),.edge 53 1,.res 3 0 (36,1),.res 2 0 (37,1),.res 7 0 (12,2),.edge 23 0,.edge 25 0,.res 2 0 (12,0),.edge 24 0,.edge 26 0,.res 5 0 (12,0),.res 26 247 (36,1),.res 0 6 (36,0),.res 24 245 (37,1),.res 0 5 (37,0),.res 2 22 (36,2),.res 1 0 (37,2),.res 21 0 (12,0),.res 6 20 (36,2),.res 5 19 (37,2),.edge 53 0,.res 2 0 (36,0),.res 2 0 (37,0),.res 5 0 (12,2),.edge 25 1,.res 1 0 (12,1),.edge 26 1,.res 3 0 (12,1),.res 43 242 (36,2),.res 0 23 (36,0),.res 41 240 (37,2),.res 0 22 (37,0),.res 2 30 (36,1),.res 1 0 (37,1),.res 38 0 (12,0),.res 6 48 (36,1),.res 5 45 (37,1),.res 1 16 (36,0),.res 1 0 (37,0),.res 4 0 (12,1),.edge 25 2,.res 1 0 (12,2),.edge 26 2,.res 3 0 (12,2),.pos 40,.edge 50 0,.res 1 0 (40,0),.edge 54 1,.res 1 0 (40,1),.pos 60,.edge 51 0,.res 1 0 (60,0),.edge 55 1,.res 1 0 (60,1),.edge 56 2,.res 6 0 (40,2),.res 2 0 (60,2),.pos 39,.res 0 1 (39,1),.edge 54 2,.res 13 0 (40,2),.edge 55 2,.res 10 0 (60,2),.edge 56 1,.res 3 0 (40,1),.res 2 0 (60,1),.res 7 0 (39,2),.edge 5 0,.res 1 0 (39,0),.edge 54 0,.edge 55 0,.edge 50 1,.res 27 0 (40,1),.res 0 3 (40,0),.edge 51 1,.res 25 0 (60,1),.res 0 5 (60,0),.res 3 22 (40,2),.res 1 0 (60,2),.res 21 0 (39,0),.res 7 20 (40,2),.res 5 19 (60,2),.edge 56 0,.res 2 0 (40,0),.res 2 0 (60,0),.res 5 0 (39,2),.edge 5 1,.res 1 0 (39,1),.edge 50 2,.res 44 0 (40,2),.res 0 20 (40,0),.edge 51 2,.res 42 0 (60,2),.res 0 22 (60,0),.res 3 30 (40,1),.res 1 0 (60,1),.res 38 0 (39,0),.res 7 49 (40,1),.res 5 45 (60,1),.res 1 16 (40,0),.res 1 0 (60,0),.res 4 0 (39,1),.edge 5 2,.res 1 0 (39,2),.pos 43,.res 0 358 (43,0),.edge 13 1,.res 1 0 (43,1),.pos 48,.res 0 366 (48,0),.edge 14 1,.res 1 0 (48,1),.edge 57 2,.res 5 0 (43,2),.res 2 0 (48,2),.pos 6,.res 0 1 (6,1),.edge 13 2,.res 12 0 (43,2),.edge 14 2,.res 10 0 (48,2),.edge 57 1,.res 3 0 (43,1),.res 2 0 (48,1),.res 7 0 (6,2),.edge 12 0,.res 1 0 (6,0),.edge 13 0,.edge 14 0,.res 24 359 (43,1),.res 0 2 (43,0),.res 22 365 (48,1),.res 0 3 (48,0),.res 2 20 (43,2),.res 1 0 (48,2),.res 19 0 (6,0),.res 6 18 (43,2),.res 5 17 (48,2),.edge 57 0,.res 2 0 (43,0),.res 2 0 (48,0),.res 5 0 (6,2),.edge 12 1,.res 1 0 (6,1),.res 39 352 (43,2),.res 0 17 (43,0),.res 37 358 (48,2),.res 0 18 (48,0),.res 2 26 (43,1),.res 1 0 (48,1),.res 34 0 (6,0),.res 6 44 (43,1),.res 5 41 (48,1),.res 1 14 (43,0),.res 1 0 (48,0),.res 4 0 (6,1),.edge 12 2,.res 1 0 (6,2),.pos 47,.res 0 151 (47,0),.res 0 466 (47,1),.pos 63,.res 0 151 (63,0),.res 0 467 (63,1),.edge 58 2,.res 4 0 (47,2),.res 2 0 (63,2),.pos 8,.res 0 1 (8,1),.res 9 457 (47,2),.res 7 456 (63,2),.edge 58 1,.res 2 0 (47,1),.res 2 0 (63,1),.res 5 0 (8,2),.res 0 288 (8,0),.res 17 150 (47,1),.res 0 503 (47,0),.res 16 150 (63,1),.res 0 502 (63,0),.res 2 15 (47,2),.res 1 0 (63,2),.res 14 0 (8,0),.res 6 471 (47,2),.res 5 470 (63,2),.edge 58 0,.res 2 0 (47,0),.res 2 0 (63,0),.res 5 0 (8,2),.res 0 285 (8,1),.res 31 148 (47,2),.res 0 517 (47,0),.res 30 148 (63,2),.res 0 516 (63,0),.res 2 22 (47,1),.res 1 0 (63,1),.res 28 0 (8,0),.res 6 503 (47,1),.res 5 502 (63,1),.res 1 13 (47,0),.res 1 0 (63,0),.res 4 0 (8,1),.res 0 284 (8,2),.pos 0,.edge 0 0,.res 1 0 (0,0),.res 0 16 (0,1),.pos 24,.res 0 139 (24,0),.res 0 365 (24,1),.res 3 52 (0,2),.res 1 0 (24,2),.pos 17,.res 0 1 (17,1),.res 8 11 (0,2),.res 6 351 (24,2),.res 1 72 (0,1),.res 1 0 (24,1),.res 4 0 (17,2),.edge 36 0,.res 1 0 (17,0),.edge 0 1,.res 18 0 (0,1),.res 0 47 (0,0),.res 16 136 (24,1),.res 0 402 (24,0),.res 2 68 (0,2),.res 1 0 (24,2),.res 15 0 (17,0),.res 6 26 (0,2),.res 5 366 (24,2),.res 1 104 (0,0),.res 1 0 (24,0),.res 4 0 (17,2),.edge 36 1,.res 1 0 (17,1),.edge 0 2,.res 33 0 (0,2),.res 0 62 (0,0),.res 31 135 (24,2),.res 0 417 (24,0),.res 2 97 (0,1),.res 1 0 (24,1),.res 30 0 (17,0),.res 6 54 (0,1),.res 5 401 (24,1),.res 1 119 (0,0),.res 1 0 (24,0),.res 4 0 (17,1),.edge 36 2,.res 1 0 (17,2),.pos 51,.edge 32 0,.res 1 0 (51,0),.edge 37 1,.res 1 0 (51,1),.pos 53,.edge 33 0,.res 1 0 (53,0),.edge 38 1,.res 1 0 (53,1),.edge 59 2,.res 6 0 (51,2),.res 2 0 (53,2),.pos 16,.res 0 1 (16,1),.edge 37 2,.res 13 0 (51,2),.edge 38 2,.res 10 0 (53,2),.edge 59 1,.res 3 0 (51,1),.res 2 0 (53,1),.res 7 0 (16,2),.edge 37 0,.edge 38 0,.res 2 55 (16,0),.edge 32 1,.res 26 0 (51,1),.res 0 4 (51,0),.edge 33 1,.res 24 0 (53,1),.res 0 6 (53,0),.res 3 21 (51,2),.res 1 0 (53,2),.res 20 0 (16,0),.res 7 19 (51,2),.res 5 18 (53,2),.edge 59 0,.res 2 0 (51,0),.res 2 0 (53,0),.res 5 0 (16,2),.res 0 56 (16,1),.edge 32 2,.res 42 0 (51,2),.res 0 20 (51,0),.edge 33 2,.res 40 0 (53,2),.res 0 22 (53,0),.res 3 28 (51,1),.res 1 0 (53,1),.res 36 0 (16,0),.res 7 47 (51,1),.res 5 43 (53,1),.res 1 15 (51,0),.res 1 0 (53,0),.res 4 0 (16,1),.res 0 56 (16,2),.pos 1,.res 0 32 (1,0),.res 0 344 (1,1),.pos 58,.edge 34 0,.res 1 0 (58,0),.edge 60 1,.res 1 0 (58,1),.res 5 334 (1,2),.res 1 0 (58,2),.pos 61,.res 0 1 (61,1),.res 10 336 (1,2),.edge 60 2,.res 8 0 (58,2),.res 2 359 (1,1),.res 1 0 (58,1),.res 5 0 (61,2),.edge 35 0,.res 1 0 (61,0),.edge 60 0,.res 20 36 (1,1),.res 0 384 (1,0),.edge 34 1,.res 20 0 (58,1),.res 0 4 (58,0),.res 3 352 (1,2),.res 1 0 (58,2),.res 17 0 (61,0),.res 7 353 (1,2),.res 5 16 (58,2),.res 1 395 (1,0),.res 1 0 (58,0),.res 4 0 (61,2),.edge 35 1,.res 1 0 (61,1),.res 35 36 (1,2),.res 0 399 (1,0),.edge 34 2,.res 35 0 (58,2),.res 0 19 (58,0),.res 3 385 (1,1),.res 1 0 (58,1),.res 32 0 (61,0),.res 7 386 (1,1),.res 5 38 (58,1),.res 1 410 (1,0),.res 1 0 (58,0),.res 4 0 (61,1),.edge 35 2,.res 1 0 (61,2),.pos 15,.res 0 32 (15,0),.res 0 17 (15,1),.res 0 3 (15,2)]
theorem smallNo : (∃ π, IsRefutation (formula 64 smallNoEdges) π ∧ bounded 3 π ∧ π.length=715) ∧
    (∀ π, IsRefutation (formula 64 smallNoEdges) π → ¬ bounded 2 π) := by
  refine ⟨?_,fun _ h => width_lower _ _ h⟩
  have replay : check 64 smallNoEdges 3 [] smallNoTrace = true := by decide +kernel
  exact sound replay .nil (by simp [bounded])
theorem smallNoUnsat : ¬ Satisfiable (formula 64 smallNoEdges) := by
  obtain ⟨π,p,_,_⟩ := smallNo.1
  exact unsat_of_refutation p
#print axioms smallNo
def largeNoEdges : Edges := [(0,1),(0,2),(0,161),(0,208),(1,2),(1,3),(2,3),(3,195),(3,197),(4,28),(4,108),(4,184),(4,200),(5,20),(5,28),(5,149),(5,184),(9,11),(9,88),(9,182),(9,201),(11,13),(11,88),(12,13),(12,202),(12,206),(13,88),(13,178),(13,181),(16,20),(16,149),(16,159),(16,162),(20,149),(24,126),(24,153),(24,189),(24,199),(25,114),(25,115),(25,195),(25,197),(28,184),(30,33),(30,56),(30,59),(31,32),(31,55),(31,57),(32,57),(32,75),(32,143),(33,34),(33,59),(33,92),(34,74),(34,103),(35,62),(35,74),(35,103),(35,117),(36,62),(36,69),(36,117),(36,194),(37,69),(37,73),(37,166),(37,194),(38,73),(38,108),(38,166),(38,200),(41,71),(41,82),(41,132),(42,43),(42,65),(42,71),(42,132),(43,44),(43,65),(44,65),(44,138),(44,141),(52,53),(52,68),(52,100),(53,54),(53,68),(54,68),(54,78),(54,96),(55,57),(55,78),(55,96),(56,59),(56,75),(56,91),(56,143),(62,117),(69,194),(71,132),(73,166),(74,103),(75,143),(78,96),(81,82),(81,84),(81,121),(81,147),(81,157),(82,159),(82,162),(84,85),(84,157),(85,128),(85,157),(85,161),(85,208),(91,189),(91,199),(92,114),(92,115),(100,101),(100,178),(100,181),(101,109),(101,110),(108,200),(109,110),(109,111),(110,111),(111,170),(111,191),(114,115),(121,122),(121,147),(122,147),(122,202),(122,206),(126,128),(126,153),(128,146),(128,153),(138,139),(138,141),(139,141),(139,170),(139,191),(146,182),(146,201),(159,162),(161,208),(170,191),(178,181),(182,201),(189,199),(195,197),(202,206)]
private def largeNoTrace : List Step := [.pos 1,.edge 0 0,.res 1 0 (1,0),.edge 5 1,.res 1 0 (1,1),.pos 2,.edge 1 0,.res 1 0 (2,0),.edge 6 1,.res 1 0 (2,1),.edge 4 2,.res 6 0 (1,2),.res 2 0 (2,2),.pos 3,.res 0 1 (3,1),.edge 5 2,.res 13 0 (1,2),.edge 6 2,.res 10 0 (2,2),.edge 4 1,.res 3 0 (1,1),.res 2 0 (2,1),.res 7 0 (3,2),.edge 5 0,.edge 6 0,.edge 7 0,.res 3 0 (3,0),.edge 8 0,.res 5 0 (3,0),.edge 0 1,.res 29 0 (1,1),.res 0 7 (1,0),.edge 1 1,.res 27 0 (2,1),.res 0 9 (2,0),.res 3 24 (1,2),.res 1 0 (2,2),.res 23 0 (3,0),.res 7 22 (1,2),.res 5 21 (2,2),.edge 4 0,.res 2 0 (1,0),.res 2 0 (2,0),.res 5 0 (3,2),.edge 7 1,.res 1 0 (3,1),.edge 8 1,.res 3 0 (3,1),.edge 0 2,.res 48 0 (1,2),.res 0 26 (1,0),.edge 1 2,.res 46 0 (2,2),.res 0 28 (2,0),.res 3 34 (1,1),.res 1 0 (2,1),.res 42 0 (3,0),.res 7 53 (1,1),.res 5 49 (2,1),.res 1 18 (1,0),.res 1 0 (2,0),.res 4 0 (3,1),.edge 7 2,.res 1 0 (3,2),.edge 8 2,.res 3 0 (3,2),.pos 11,.edge 17 0,.res 1 0 (11,0),.edge 21 1,.res 1 0 (11,1),.pos 88,.edge 18 0,.res 1 0 (88,0),.edge 26 1,.res 1 0 (88,1),.edge 22 2,.res 6 0 (11,2),.res 2 0 (88,2),.pos 13,.res 0 1 (13,1),.edge 21 2,.res 13 0 (11,2),.edge 26 2,.res 10 0 (88,2),.edge 22 1,.res 3 0 (11,1),.res 2 0 (88,1),.res 7 0 (13,2),.edge 21 0,.edge 23 0,.res 2 0 (13,0),.edge 27 0,.res 4 0 (13,0),.edge 26 0,.edge 28 0,.res 7 0 (13,0),.edge 17 1,.res 31 0 (11,1),.res 0 9 (11,0),.edge 18 1,.res 29 0 (88,1),.res 0 7 (88,0),.res 3 26 (11,2),.res 1 0 (88,2),.res 25 0 (13,0),.res 7 24 (11,2),.res 5 23 (88,2),.edge 22 0,.res 2 0 (11,0),.res 2 0 (88,0),.res 5 0 (13,2),.edge 23 1,.res 1 0 (13,1),.edge 27 1,.res 3 0 (13,1),.edge 28 1,.res 5 0 (13,1),.edge 17 2,.res 52 0 (11,2),.res 0 30 (11,0),.edge 18 2,.res 50 0 (88,2),.res 0 28 (88,0),.res 3 38 (11,1),.res 1 0 (88,1),.res 46 0 (13,0),.res 7 57 (11,1),.res 5 53 (88,1),.res 1 20 (11,0),.res 1 0 (88,0),.res 4 0 (13,1),.edge 23 2,.res 1 0 (13,2),.edge 27 2,.res 3 0 (13,2),.edge 28 2,.res 5 0 (13,2),.pos 30,.edge 43 0,.res 1 0 (30,0),.edge 44 1,.res 1 0 (30,1),.pos 59,.edge 53 0,.res 1 0 (59,0),.edge 96 1,.res 1 0 (59,1),.edge 45 2,.res 6 0 (30,2),.res 2 0 (59,2),.pos 56,.res 0 1 (56,1),.edge 44 2,.res 13 0 (30,2),.edge 96 2,.res 10 0 (59,2),.edge 45 1,.res 3 0 (30,1),.res 2 0 (59,1),.res 7 0 (56,2),.edge 44 0,.edge 99 0,.res 2 0 (56,0),.edge 97 0,.res 4 0 (56,0),.edge 96 0,.edge 98 0,.res 7 0 (56,0),.edge 43 1,.res 31 0 (30,1),.res 0 9 (30,0),.edge 53 1,.res 29 0 (59,1),.res 0 7 (59,0),.res 3 26 (30,2),.res 1 0 (59,2),.res 25 0 (56,0),.res 7 24 (30,2),.res 5 23 (59,2),.edge 45 0,.res 2 0 (30,0),.res 2 0 (59,0),.res 5 0 (56,2),.edge 99 1,.res 1 0 (56,1),.edge 97 1,.res 3 0 (56,1),.edge 98 1,.res 5 0 (56,1),.edge 43 2,.res 52 0 (30,2),.res 0 30 (30,0),.edge 53 2,.res 50 0 (59,2),.res 0 28 (59,0),.res 3 38 (30,1),.res 1 0 (59,1),.res 46 0 (56,0),.res 7 57 (30,1),.res 5 53 (59,1),.res 1 20 (30,0),.res 1 0 (59,0),.res 4 0 (56,1),.edge 99 2,.res 1 0 (56,2),.edge 97 2,.res 3 0 (56,2),.edge 98 2,.res 5 0 (56,2),.pos 31,.edge 46 0,.res 1 0 (31,0),.edge 47 1,.res 1 0 (31,1),.pos 57,.edge 49 0,.res 1 0 (57,0),.edge 93 1,.res 1 0 (57,1),.edge 48 2,.res 6 0 (31,2),.res 2 0 (57,2),.pos 55,.res 0 1 (55,1),.edge 47 2,.res 13 0 (31,2),.edge 93 2,.res 10 0 (57,2),.edge 48 1,.res 3 0 (31,1),.res 2 0 (57,1),.res 7 0 (55,2),.edge 47 0,.edge 95 0,.res 2 0 (55,0),.edge 93 0,.edge 94 0,.res 5 0 (55,0),.edge 46 1,.res 29 0 (31,1),.res 0 7 (31,0),.edge 49 1,.res 27 0 (57,1),.res 0 7 (57,0),.res 3 24 (31,2),.res 1 0 (57,2),.res 23 0 (55,0),.res 7 22 (31,2),.res 5 21 (57,2),.edge 48 0,.res 2 0 (31,0),.res 2 0 (57,0),.res 5 0 (55,2),.edge 95 1,.res 1 0 (55,1),.edge 94 1,.res 3 0 (55,1),.edge 46 2,.res 48 0 (31,2),.res 0 26 (31,0),.edge 49 2,.res 46 0 (57,2),.res 0 26 (57,0),.res 3 34 (31,1),.res 1 0 (57,1),.res 42 0 (55,0),.res 7 53 (31,1),.res 5 49 (57,1),.res 1 18 (31,0),.res 1 0 (57,0),.res 4 0 (55,1),.edge 95 2,.res 1 0 (55,2),.edge 94 2,.res 3 0 (55,2),.pos 53,.edge 85 0,.res 1 0 (53,0),.edge 88 1,.res 1 0 (53,1),.pos 68,.edge 86 0,.res 1 0 (68,0),.edge 90 1,.res 1 0 (68,1),.edge 89 2,.res 6 0 (53,2),.res 2 0 (68,2),.pos 54,.res 0 1 (54,1),.edge 88 2,.res 13 0 (53,2),.edge 90 2,.res 10 0 (68,2),.edge 89 1,.res 3 0 (53,1),.res 2 0 (68,1),.res 7 0 (54,2),.edge 88 0,.edge 92 0,.res 2 0 (54,0),.edge 90 0,.edge 91 0,.res 5 0 (54,0),.edge 85 1,.res 29 0 (53,1),.res 0 7 (53,0),.edge 86 1,.res 27 0 (68,1),.res 0 7 (68,0),.res 3 24 (53,2),.res 1 0 (68,2),.res 23 0 (54,0),.res 7 22 (53,2),.res 5 21 (68,2),.edge 89 0,.res 2 0 (53,0),.res 2 0 (68,0),.res 5 0 (54,2),.edge 92 1,.res 1 0 (54,1),.edge 91 1,.res 3 0 (54,1),.edge 85 2,.res 48 0 (53,2),.res 0 26 (53,0),.edge 86 2,.res 46 0 (68,2),.res 0 26 (68,0),.res 3 34 (53,1),.res 1 0 (68,1),.res 42 0 (54,0),.res 7 53 (53,1),.res 5 49 (68,1),.res 1 18 (53,0),.res 1 0 (68,0),.res 4 0 (54,1),.edge 92 2,.res 1 0 (54,2),.edge 91 2,.res 3 0 (54,2),.pos 75,.edge 50 0,.res 1 0 (75,0),.res 0 157 (75,1),.pos 143,.edge 51 0,.res 1 0 (143,0),.res 0 163 (143,1),.edge 105 2,.res 5 0 (75,2),.res 2 0 (143,2),.pos 33,.res 0 1 (33,1),.res 10 147 (75,2),.res 7 150 (143,2),.edge 105 1,.res 2 0 (75,1),.res 2 0 (143,1),.res 5 0 (33,2),.edge 54 0,.res 1 0 (33,0),.res 2 194 (33,0),.edge 50 1,.res 22 0 (75,1),.res 0 200 (75,0),.edge 51 1,.res 21 0 (143,1),.res 0 205 (143,0),.res 3 19 (75,2),.res 1 0 (143,2),.res 18 0 (33,0),.res 7 165 (75,2),.res 5 168 (143,2),.edge 105 0,.res 2 0 (75,0),.res 2 0 (143,0),.res 5 0 (33,2),.edge 54 1,.res 1 0 (33,1),.res 2 191 (33,1),.edge 50 2,.res 40 0 (75,2),.res 0 218 (75,0),.edge 51 2,.res 39 0 (143,2),.res 0 223 (143,0),.res 3 30 (75,1),.res 1 0 (143,1),.res 36 0 (33,0),.res 7 203 (75,1),.res 5 206 (143,1),.res 1 17 (75,0),.res 1 0 (143,0),.res 4 0 (33,1),.edge 54 2,.res 1 0 (33,2),.res 2 188 (33,2),.pos 78,.res 0 161 (78,0),.res 0 77 (78,1),.pos 96,.res 0 167 (96,0),.res 0 82 (96,1),.edge 106 2,.res 4 0 (78,2),.res 2 0 (96,2),.pos 52,.res 0 1 (52,1),.res 9 68 (78,2),.res 7 71 (96,2),.edge 106 1,.res 2 0 (78,1),.res 2 0 (96,1),.res 5 0 (52,2),.edge 87 0,.res 1 0 (52,0),.res 18 160 (78,1),.res 0 114 (78,0),.res 17 164 (96,1),.res 0 119 (96,0),.res 2 16 (78,2),.res 1 0 (96,2),.res 15 0 (52,0),.res 6 83 (78,2),.res 5 86 (96,2),.edge 106 0,.res 2 0 (78,0),.res 2 0 (96,0),.res 5 0 (52,2),.edge 87 1,.res 1 0 (52,1),.res 33 157 (78,2),.res 0 129 (78,0),.res 32 161 (96,2),.res 0 134 (96,0),.res 2 24 (78,1),.res 1 0 (96,1),.res 30 0 (52,0),.res 6 116 (78,1),.res 5 119 (96,1),.res 1 14 (78,0),.res 1 0 (96,0),.res 4 0 (52,1),.edge 87 2,.res 1 0 (52,2),.pos 84,.edge 108 0,.res 1 0 (84,0),.edge 114 1,.res 1 0 (84,1),.pos 157,.edge 111 0,.res 1 0 (157,0),.edge 117 1,.res 1 0 (157,1),.edge 115 2,.res 6 0 (84,2),.res 2 0 (157,2),.pos 85,.res 0 1 (85,1),.edge 114 2,.res 13 0 (84,2),.edge 117 2,.res 10 0 (157,2),.edge 115 1,.res 3 0 (84,1),.res 2 0 (157,1),.res 7 0 (85,2),.edge 114 0,.edge 117 0,.edge 119 0,.res 3 0 (85,0),.edge 118 0,.res 5 0 (85,0),.edge 116 0,.res 7 0 (85,0),.edge 108 1,.res 31 0 (84,1),.res 0 9 (84,0),.edge 111 1,.res 29 0 (157,1),.res 0 11 (157,0),.res 3 26 (84,2),.res 1 0 (157,2),.res 25 0 (85,0),.res 7 24 (84,2),.res 5 23 (157,2),.edge 115 0,.res 2 0 (84,0),.res 2 0 (157,0),.res 5 0 (85,2),.edge 119 1,.res 1 0 (85,1),.edge 118 1,.res 3 0 (85,1),.edge 116 1,.res 5 0 (85,1),.edge 108 2,.res 52 0 (84,2),.res 0 30 (84,0),.edge 111 2,.res 50 0 (157,2),.res 0 32 (157,0),.res 3 38 (84,1),.res 1 0 (157,1),.res 46 0 (85,0),.res 7 57 (84,1),.res 5 53 (157,1),.res 1 20 (84,0),.res 1 0 (157,0),.res 4 0 (85,1),.edge 119 2,.res 1 0 (85,2),.edge 118 2,.res 3 0 (85,2),.edge 116 2,.res 5 0 (85,2),.pos 114,.edge 38 0,.res 1 0 (114,0),.edge 122 1,.res 1 0 (114,1),.pos 115,.edge 39 0,.res 1 0 (115,0),.edge 123 1,.res 1 0 (115,1),.edge 135 2,.res 6 0 (114,2),.res 2 0 (115,2),.pos 92,.res 0 1 (92,1),.edge 122 2,.res 13 0 (114,2),.edge 123 2,.res 10 0 (115,2),.edge 135 1,.res 3 0 (114,1),.res 2 0 (115,1),.res 7 0 (92,2),.edge 123 0,.edge 122 0,.res 2 181 (92,0),.edge 38 1,.res 26 0 (114,1),.res 0 3 (114,0),.edge 39 1,.res 24 0 (115,1),.res 0 7 (115,0),.res 3 21 (114,2),.res 1 0 (115,2),.res 20 0 (92,0),.res 7 19 (114,2),.res 5 18 (115,2),.edge 135 0,.res 2 0 (114,0),.res 2 0 (115,0),.res 5 0 (92,2),.res 0 179 (92,1),.edge 38 2,.res 42 0 (114,2),.res 0 19 (114,0),.edge 39 2,.res 40 0 (115,2),.res 0 23 (115,0),.res 3 28 (114,1),.res 1 0 (115,1),.res 36 0 (92,0),.res 7 47 (114,1),.res 5 43 (115,1),.res 1 15 (114,0),.res 1 0 (115,0),.res 4 0 (92,1),.res 0 177 (92,2),.pos 121,.edge 109 0,.res 1 0 (121,0),.edge 136 1,.res 1 0 (121,1),.pos 147,.edge 110 0,.res 1 0 (147,0),.edge 138 1,.res 1 0 (147,1),.edge 137 2,.res 6 0 (121,2),.res 2 0 (147,2),.pos 122,.res 0 1 (122,1),.edge 136 2,.res 13 0 (121,2),.edge 138 2,.res 10 0 (147,2),.edge 137 1,.res 3 0 (121,1),.res 2 0 (147,1),.res 7 0 (122,2),.edge 136 0,.edge 138 0,.edge 139 0,.res 3 0 (122,0),.edge 140 0,.res 5 0 (122,0),.edge 109 1,.res 29 0 (121,1),.res 0 7 (121,0),.edge 110 1,.res 27 0 (147,1),.res 0 9 (147,0),.res 3 24 (121,2),.res 1 0 (147,2),.res 23 0 (122,0),.res 7 22 (121,2),.res 5 21 (147,2),.edge 137 0,.res 2 0 (121,0),.res 2 0 (147,0),.res 5 0 (122,2),.edge 139 1,.res 1 0 (122,1),.edge 140 1,.res 3 0 (122,1),.edge 109 2,.res 48 0 (121,2),.res 0 26 (121,0),.edge 110 2,.res 46 0 (147,2),.res 0 28 (147,0),.res 3 34 (121,1),.res 1 0 (147,1),.res 42 0 (122,0),.res 7 53 (121,1),.res 5 49 (147,1),.res 1 18 (121,0),.res 1 0 (147,0),.res 4 0 (122,1),.edge 139 2,.res 1 0 (122,2),.edge 140 2,.res 3 0 (122,2),.pos 126,.edge 34 0,.res 1 0 (126,0),.edge 141 1,.res 1 0 (126,1),.pos 153,.edge 35 0,.res 1 0 (153,0),.edge 144 1,.res 1 0 (153,1),.edge 142 2,.res 6 0 (126,2),.res 2 0 (153,2),.pos 128,.res 0 1 (128,1),.edge 141 2,.res 13 0 (126,2),.edge 144 2,.res 10 0 (153,2),.edge 142 1,.res 3 0 (126,1),.res 2 0 (153,1),.res 7 0 (128,2),.edge 141 0,.edge 144 0,.edge 143 0,.res 3 0 (128,0),.res 4 191 (128,0),.edge 34 1,.res 28 0 (126,1),.res 0 6 (126,0),.edge 35 1,.res 26 0 (153,1),.res 0 8 (153,0),.res 3 23 (126,2),.res 1 0 (153,2),.res 22 0 (128,0),.res 7 21 (126,2),.res 5 20 (153,2),.edge 142 0,.res 2 0 (126,0),.res 2 0 (153,0),.res 5 0 (128,2),.edge 143 1,.res 1 0 (128,1),.res 2 188 (128,1),.edge 34 2,.res 46 0 (126,2),.res 0 24 (126,0),.edge 35 2,.res 44 0 (153,2),.res 0 26 (153,0),.res 3 32 (126,1),.res 1 0 (153,1),.res 40 0 (128,0),.res 7 51 (126,1),.res 5 47 (153,1),.res 1 17 (126,0),.res 1 0 (153,0),.res 4 0 (128,1),.edge 143 2,.res 1 0 (128,2),.res 2 185 (128,2),.pos 161,.edge 2 0,.res 1 0 (161,0),.res 0 211 (161,1),.pos 208,.edge 3 0,.res 1 0 (208,0),.res 0 217 (208,1),.edge 153 2,.res 5 0 (161,2),.res 2 0 (208,2),.pos 81,.res 0 1 (81,1),.res 10 201 (161,2),.res 7 204 (208,2),.edge 153 1,.res 2 0 (161,1),.res 2 0 (208,1),.res 5 0 (81,2),.res 0 121 (81,0),.res 1 120 (81,0),.res 2 56 (81,0),.edge 2 1,.res 22 0 (161,1),.res 0 253 (161,0),.edge 3 1,.res 21 0 (208,1),.res 0 258 (208,0),.res 3 19 (161,2),.res 1 0 (208,2),.res 18 0 (81,0),.res 7 219 (161,2),.res 5 222 (208,2),.edge 153 0,.res 2 0 (161,0),.res 2 0 (208,0),.res 5 0 (81,2),.res 0 120 (81,1),.res 1 119 (81,1),.res 2 56 (81,1),.edge 2 2,.res 40 0 (161,2),.res 0 271 (161,0),.edge 3 2,.res 39 0 (208,2),.res 0 276 (208,0),.res 3 30 (161,1),.res 1 0 (208,1),.res 36 0 (81,0),.res 7 257 (161,1),.res 5 260 (208,1),.res 1 17 (161,0),.res 1 0 (208,0),.res 4 0 (81,1),.res 0 119 (81,2),.res 1 118 (81,2),.res 2 56 (81,2),.pos 178,.res 0 669 (178,0),.edge 125 1,.res 1 0 (178,1),.pos 181,.res 0 670 (181,0),.edge 126 1,.res 1 0 (181,1),.edge 155 2,.res 5 0 (178,2),.res 2 0 (181,2),.pos 100,.res 0 1 (100,1),.edge 125 2,.res 12 0 (178,2),.edge 126 2,.res 10 0 (181,2),.edge 155 1,.res 3 0 (178,1),.res 2 0 (181,1),.res 7 0 (100,2),.edge 125 0,.edge 126 0,.res 2 367 (100,0),.res 23 670 (178,1),.res 0 3 (178,0),.res 21 670 (181,1),.res 0 4 (181,0),.res 2 19 (178,2),.res 1 0 (181,2),.res 18 0 (100,0),.res 6 17 (178,2),.res 5 16 (181,2),.edge 155 0,.res 2 0 (178,0),.res 2 0 (181,0),.res 5 0 (100,2),.res 0 366 (100,1),.res 37 664 (178,2),.res 0 17 (178,0),.res 35 664 (181,2),.res 0 18 (181,0),.res 2 24 (178,1),.res 1 0 (181,1),.res 32 0 (100,0),.res 6 42 (178,1),.res 5 39 (181,1),.res 1 13 (178,0),.res 1 0 (181,0),.res 4 0 (100,1),.res 0 365 (100,2),.pos 182,.edge 19 0,.res 1 0 (182,0),.edge 150 1,.res 1 0 (182,1),.pos 201,.edge 20 0,.res 1 0 (201,0),.edge 151 1,.res 1 0 (201,1),.edge 156 2,.res 6 0 (182,2),.res 2 0 (201,2),.pos 146,.res 0 1 (146,1),.edge 150 2,.res 13 0 (182,2),.edge 151 2,.res 10 0 (201,2),.edge 156 1,.res 3 0 (182,1),.res 2 0 (201,1),.res 7 0 (146,2),.edge 150 0,.edge 151 0,.res 2 169 (146,0),.edge 19 1,.res 26 0 (182,1),.res 0 4 (182,0),.edge 20 1,.res 24 0 (201,1),.res 0 6 (201,0),.res 3 21 (182,2),.res 1 0 (201,2),.res 20 0 (146,0),.res 7 19 (182,2),.res 5 18 (201,2),.edge 156 0,.res 2 0 (182,0),.res 2 0 (201,0),.res 5 0 (146,2),.res 0 167 (146,1),.edge 19 2,.res 42 0 (182,2),.res 0 20 (182,0),.edge 20 2,.res 40 0 (201,2),.res 0 22 (201,0),.res 3 28 (182,1),.res 1 0 (201,1),.res 36 0 (146,0),.res 7 47 (182,1),.res 5 43 (201,1),.res 1 15 (182,0),.res 1 0 (201,0),.res 4 0 (146,1),.res 0 165 (146,2),.pos 189,.edge 36 0,.res 1 0 (189,0),.edge 120 1,.res 1 0 (189,1),.pos 199,.edge 37 0,.res 1 0 (199,0),.edge 121 1,.res 1 0 (199,1),.edge 157 2,.res 6 0 (189,2),.res 2 0 (199,2),.pos 91,.res 0 1 (91,1),.edge 120 2,.res 13 0 (189,2),.edge 121 2,.res 10 0 (199,2),.edge 157 1,.res 3 0 (189,1),.res 2 0 (199,1),.res 7 0 (91,2),.edge 120 0,.edge 121 0,.res 2 531 (91,0),.edge 36 1,.res 26 0 (189,1),.res 0 4 (189,0),.edge 37 1,.res 24 0 (199,1),.res 0 6 (199,0),.res 3 21 (189,2),.res 1 0 (199,2),.res 20 0 (91,0),.res 7 19 (189,2),.res 5 18 (199,2),.edge 157 0,.res 2 0 (189,0),.res 2 0 (199,0),.res 5 0 (91,2),.res 0 529 (91,1),.edge 36 2,.res 42 0 (189,2),.res 0 20 (189,0),.edge 37 2,.res 40 0 (199,2),.res 0 22 (199,0),.res 3 28 (189,1),.res 1 0 (199,1),.res 36 0 (91,0),.res 7 47 (189,1),.res 5 43 (199,1),.res 1 15 (189,0),.res 1 0 (199,0),.res 4 0 (91,1),.res 0 527 (91,2),.pos 195,.res 0 901 (195,0),.edge 40 1,.res 1 0 (195,1),.pos 197,.res 0 903 (197,0),.edge 41 1,.res 1 0 (197,1),.edge 158 2,.res 5 0 (195,2),.res 2 0 (197,2),.pos 25,.res 0 1 (25,1),.edge 40 2,.res 12 0 (195,2),.edge 41 2,.res 10 0 (197,2),.edge 158 1,.res 3 0 (195,1),.res 2 0 (197,1),.res 7 0 (25,2),.edge 40 0,.edge 41 0,.res 2 405 (25,0),.res 23 905 (195,1),.res 0 3 (195,0),.res 21 905 (197,1),.res 0 4 (197,0),.res 2 19 (195,2),.res 1 0 (197,2),.res 18 0 (25,0),.res 6 17 (195,2),.res 5 16 (197,2),.edge 158 0,.res 2 0 (195,0),.res 2 0 (197,0),.res 5 0 (25,2),.res 0 403 (25,1),.res 37 901 (195,2),.res 0 17 (195,0),.res 35 901 (197,2),.res 0 18 (197,0),.res 2 24 (195,1),.res 1 0 (197,1),.res 32 0 (25,0),.res 6 42 (195,1),.res 5 39 (197,1),.res 1 13 (195,0),.res 1 0 (197,0),.res 4 0 (25,1),.res 0 401 (25,2),.pos 24,.res 0 252 (24,0),.res 0 125 (24,1),.pos 32,.res 0 31 (32,0),.res 0 183 (32,1),.res 3 57 (24,2),.res 1 0 (32,2),.pos 9,.res 0 1 (9,1),.res 8 118 (24,2),.res 6 176 (32,2),.res 1 78 (24,1),.res 1 0 (32,1),.res 4 0 (9,2),.res 0 901 (9,0),.res 15 249 (24,1),.res 0 156 (24,0),.res 14 31 (32,1),.res 0 211 (32,0),.res 2 71 (24,2),.res 1 0 (32,2),.res 13 0 (9,0),.res 6 131 (24,2),.res 5 189 (32,2),.res 1 107 (24,0),.res 1 0 (32,0),.res 4 0 (9,2),.res 0 892 (9,1),.res 28 245 (24,2),.res 0 169 (24,0),.res 27 31 (32,2),.res 0 224 (32,0),.res 2 99 (24,1),.res 1 0 (32,1),.res 26 0 (9,0),.res 6 159 (24,1),.res 5 215 (32,1),.res 1 120 (24,0),.res 1 0 (32,0),.res 4 0 (9,1),.res 0 885 (9,2),.pos 0,.res 0 27 (0,0),.res 0 278 (0,1),.pos 202,.edge 24 0,.res 1 0 (202,0),.edge 159 1,.res 1 0 (202,1),.res 5 268 (0,2),.res 1 0 (202,2),.pos 206,.res 0 1 (206,1),.res 10 271 (0,2),.edge 159 2,.res 8 0 (202,2),.res 2 292 (0,1),.res 1 0 (202,1),.res 5 0 (206,2),.edge 25 0,.res 1 0 (206,0),.edge 159 0,.res 20 34 (0,1),.res 0 316 (0,0),.edge 24 1,.res 20 0 (202,1),.res 0 4 (202,0),.res 3 286 (0,2),.res 1 0 (202,2),.res 17 0 (206,0),.res 7 288 (0,2),.res 5 16 (202,2),.res 1 326 (0,0),.res 1 0 (202,0),.res 4 0 (206,2),.edge 25 1,.res 1 0 (206,1),.res 35 36 (0,2),.res 0 331 (0,0),.edge 24 2,.res 35 0 (202,2),.res 0 19 (202,0),.res 3 318 (0,1),.res 1 0 (202,1),.res 32 0 (206,0),.res 7 320 (0,1),.res 5 38 (202,1),.res 1 341 (0,0),.res 1 0 (202,0),.res 4 0 (206,1),.edge 25 2,.res 1 0 (206,2),.pos 12,.res 0 32 (12,0),.res 0 17 (12,1),.res 0 3 (12,2)]
theorem largeNo : (∃ π, IsRefutation (formula 212 largeNoEdges) π ∧ bounded 3 π ∧ π.length=1075) ∧
    (∀ π, IsRefutation (formula 212 largeNoEdges) π → ¬ bounded 2 π) := by
  refine ⟨?_,fun _ h => width_lower _ _ h⟩
  have replay : check 212 largeNoEdges 3 [] largeNoTrace = true := by decide +kernel
  exact sound replay .nil (by simp [bounded])
theorem largeNoUnsat : ¬ Satisfiable (formula 212 largeNoEdges) := by
  obtain ⟨π,p,_,_⟩ := largeNo.1
  exact unsat_of_refutation p
#print axioms largeNo
def smallYesEdges : Edges := [(0,1),(0,13),(0,35),(1,31),(1,33),(1,39),(5,13),(5,35),(5,36),(5,37),(7,8),(7,9),(7,10),(8,10),(8,20),(9,10),(9,47),(9,63),(12,36),(12,37),(12,47),(12,63),(13,35),(14,31),(14,33),(14,58),(14,61),(15,51),(15,53),(15,58),(15,61),(16,17),(16,51),(16,53),(17,18),(17,62),(18,19),(18,62),(19,22),(19,24),(19,25),(19,62),(20,22),(20,25),(22,25),(24,40),(24,60),(31,33),(36,37),(39,40),(39,60),(40,60),(47,63),(51,53),(58,61)]
private def smallYesColors : Array (Fin 3) := #[1,2,0,0,0,1,0,2,1,1,0,0,1,0,2,2,2,0,1,0,0,0,2,0,1,1,0,0,0,0,0,0,0,1,0,2,0,2,0,1,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,2,2]
theorem smallYes : Satisfiable (formula 64 smallYesEdges) :=
  sat_of_coloring (fun i => smallYesColors[i]?.getD 0) (by decide +kernel)
#print axioms smallYes
def largeYesEdges : Edges := [(4,28),(4,108),(4,184),(4,200),(5,20),(5,28),(5,149),(5,184),(8,9),(8,203),(8,205),(9,11),(9,88),(9,182),(9,201),(11,13),(11,88),(12,13),(12,202),(12,206),(13,88),(13,178),(13,181),(16,20),(16,149),(16,159),(16,162),(20,149),(24,126),(24,153),(24,189),(24,199),(28,184),(30,33),(30,56),(30,59),(31,32),(31,55),(31,57),(32,57),(32,75),(32,143),(33,34),(33,59),(34,74),(34,103),(35,62),(35,74),(35,103),(35,117),(36,62),(36,69),(36,117),(36,194),(37,69),(37,73),(37,166),(37,194),(38,73),(38,108),(38,166),(38,200),(42,43),(42,65),(42,119),(43,44),(43,65),(44,65),(44,72),(44,135),(45,72),(45,77),(45,135),(45,136),(46,58),(46,77),(46,136),(46,183),(47,58),(47,70),(47,113),(47,183),(48,70),(48,79),(48,97),(48,113),(49,51),(49,79),(49,97),(51,63),(51,172),(52,53),(52,63),(52,68),(52,100),(52,172),(53,54),(53,68),(54,68),(54,78),(54,96),(55,57),(55,78),(55,96),(56,59),(56,75),(56,91),(56,143),(58,183),(62,117),(63,172),(69,194),(70,113),(72,135),(73,166),(74,103),(75,143),(77,136),(78,96),(79,97),(81,82),(81,84),(81,157),(81,203),(81,205),(82,118),(82,120),(82,159),(82,162),(84,85),(84,157),(85,128),(85,157),(91,189),(91,199),(100,178),(100,181),(108,200),(118,119),(118,120),(119,120),(119,123),(119,129),(122,123),(122,129),(122,202),(122,206),(123,129),(126,128),(126,153),(128,146),(128,153),(146,182),(146,201),(159,162),(178,181),(182,201),(189,199),(202,206),(203,205)]
private def largeYesColors : Array (Fin 3) := #[0,0,0,0,1,1,0,0,0,2,0,1,1,2,0,0,1,0,0,0,2,0,0,0,1,0,0,0,2,0,1,2,0,0,1,1,1,1,1,0,0,0,2,0,2,2,2,2,2,2,0,0,0,2,0,0,0,1,1,2,0,0,0,2,0,1,0,0,1,0,1,0,0,0,0,1,0,0,2,0,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,1,0,0,1,2,0,0,2,0,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,2,1,0,1,0,2,2,0,0,0,0,0]
theorem largeYes : Satisfiable (formula 212 largeYesEdges) :=
  sat_of_coloring (fun i => largeYesColors[i]?.getD 0) (by decide +kernel)
#print axioms largeYes
end TernaryFaceResolution.Checked
