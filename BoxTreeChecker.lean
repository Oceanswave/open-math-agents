import IntegerBoxCuts
namespace MinkowskiProjective.Bounds
open Finset Set OMA.S_oeis_a048820
instance : Inhabited Window:=⟨window 0 0⟩
inductive Axis | a | b | c | d deriving DecidableEq
def coord (i : Axis) (v : Four α) : α:=match i with
  | .a=>v.a | .b=>v.b | .c=>v.c | .d=>v.d
def put (i : Axis) (v : Four α) (z : α) : Four α:=match i with
  | .a=>{v with a:=z} | .b=>{v with b:=z} | .c=>{v with c:=z} | .d=>{v with d:=z}
def mid (r : Region) (i : Axis) : ℤ:=(coord i r.l+coord i r.h)/2
def left (r : Region) (i : Axis) : Region:=⟨r.l,put i r.h (mid r i)⟩
def right (r : Region) (i : Axis) : Region:=⟨put i r.l (mid r i),r.h⟩
theorem bisect {r : Region} {v : Four ℝ} (h : Contains r v) (i : Axis) :
    Contains (left r i) v ∨ Contains (right r i) v := by
  rcases le_total (coord i v) (mid r i:ℝ) with lo|hi
  · left
    cases i <;> simp only [Contains,between,Below,castFour,Four.map,left,put,coord] at h lo ⊢ <;> tauto
  · right
    cases i <;> simp only [Contains,between,Below,castFour,Four.map,right,put,coord] at h hi ⊢ <;> tauto

def selectRows (T : Array Window) (r : Region) (ids : List ℕ) := ids.filter (fun i=>passes r T[i]!)
def SoundFor (T : Array Window) (Q : Finset ℕ) (v : Four ℝ) :=
  ∀ r,Contains r v → ∀ i∈Q,passes r T[i]! =true
def Cert (T : Array Window) (K : ℕ) (r : Region) (ids : List ℕ) :=
  ∀ Q v,SoundFor T Q v → Contains r v → (∀ i∈Q,i∈ids) → Q.card≤K

private theorem keep {T : Array Window} {Q : Finset ℕ} {v : Four ℝ} {r : Region} {ids : List ℕ}
    (ok : SoundFor T Q v) (atR : Contains r v) (all : ∀ i∈Q,i∈ids) :
    ∀ i∈Q,i∈selectRows T r ids:=by
  intro i hi
  exact List.mem_filter.mpr ⟨all _ hi,ok r atR i hi⟩
theorem leafCert {T : Array Window} {K : ℕ} {r : Region} {ids : List ℕ}
    (pass : (selectRows T r ids).length≤K) : Cert T K r ids := by
  intro Q v sound actual all
  have small : Q⊆(selectRows T r ids).toFinset:=fun i hi=>List.mem_toFinset.mpr (keep sound actual all i hi)
  exact (Finset.card_le_card small).trans ((selectRows T r ids).toFinset_card_le.trans pass)
theorem divideCert {T : Array Window} {K : ℕ} {r : Region} {ids : List ℕ} (i : Axis)
    (l : Cert T K (left r i) ids) (h : Cert T K (right r i) ids) : Cert T K r ids := by
  intro Q v ok within all
  rcases bisect within i with a|b
  · exact l Q v ok a all
  · exact h Q v ok b all

inductive Tree | leaf | node (i : Axis) (l r : Tree)
def inspectTree (T : Array Window) (K : ℕ) (r : Region) (ids : List ℕ) : Tree→Bool
  | .leaf=>decide ((selectRows T r ids).length≤K)
  | .node i a b=>
    let live:=selectRows T r ids
    inspectTree T K (left r i) live a && inspectTree T K (right r i) live b
theorem inspect_sound {T : Array Window} {K : ℕ} {r : Region} {ids : List ℕ} {t : Tree}
    (h : inspectTree T K r ids t=true) : Cert T K r ids := by
  induction t generalizing r ids with
  | leaf=>exact leafCert (of_decide_eq_true h)
  | node i a b ih jh=>
    obtain ⟨goodA,goodB⟩:=Bool.and_eq_true_iff.mp h
    intro Q v ok within all
    rcases bisect within i with u|z
    · exact ih goodA Q v ok u (keep ok within all)
    · exact jh goodB Q v ok z (keep ok within all)
#print axioms inspect_sound
end MinkowskiProjective.Bounds

