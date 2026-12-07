import SevenException
namespace PrimeFourthCover.Seven
open PrimeFourthWindows PrimeFourthWide PrimeFourthUniversal.Cross
def chunk : ℕ := 10000000
def mask (n : ℕ) := (1 <<< n)-1
def bankN (step count x : ℕ) := (List.range count).map fun i => (x >>> (step*i)) &&& mask (2*step)
abbrev bank := bankN chunk 36
def fastPart (lo w : ℕ) (v : Tile) :=
  let i:=lo-v.1
  let word:=((bank (baseWord (7-v.2.length)))[i/chunk]?.getD 0)
  (word >>> (i%chunk)) &&& mask w

private theorem extract (x ix w step count : ℕ) (pos : 0 < step) (width : w ≤ step) (ib : ix/step < count) :
    (((bankN step count x)[ix/step]?.getD 0) >>> (ix%step)) &&& mask w=capWord (x >>> ix) w := by
  have atI : ((bankN step count x)[ix/step]?.getD 0)=((x >>> (step*(ix/step))) &&& mask (2*step)) := by
    simp [bankN,List.getElem?_map,List.getElem?_range,ib]
  rw [atI,cap_mask]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  have ident := Nat.mod_add_div ix step
  have less := Nat.mod_lt ix pos
  by_cases wi : i < w
  · have hi : ix%step+i < 2*step := by omega
    have eq : step*(ix/step)+(ix%step+i)=ix+i := by omega
    simp [eq,hi,wi]
  · simp [wi]

theorem part_eq {lo w : ℕ} (v : Tile) (width : w ≤ chunk) (small : lo-v.1 < maxQ) :
    fastPart lo w v=part lo w v :=
  extract (baseWord (7-v.2.length)) (lo-v.1) w chunk 36 (by decide) width (by change (lo-v.1)/10000000 < 36;change lo-v.1 < 360000000 at small;omega)

def layers (lo w : ℕ) : List Tile → ℕ
  | [] => 0
  | v::vs => fastPart lo w v ||| layers lo w vs

theorem layers_eq {lo hi : ℕ} {vs : List Tile} (fit : hi+1-lo ≤ chunk) (nonempty : lo ≤ hi)
    (cert : vs.all (valid lo hi)=true) : layers lo (hi+1-lo) vs=layer lo (hi+1-lo) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
    have spec := of_decide_eq_true (Bool.and_eq_true_iff.mp head).1
    have bound : hi-v.1 < maxQ := spec.2.2.2.2.2.2
    simp only [layers,layer,ih tail,part_eq v fit (by omega : lo-v.1 < maxQ)]

structure Slab where
  first : ℕ
  last : ℕ
  tiles : List Tile
  exception : Option ℕ
def Slab.pass (s : Slab) := decide (layers s.first (s.last+1-s.first) s.tiles ||| rescue s.first s.exception=mask (s.last+1-s.first))

theorem Slab.reach {s : Slab} (width : s.last+1-s.first ≤ chunk) (backup : ∀ t ∈ s.exception, Reach 7 t)
    (legal : s.tiles.all (valid s.first s.last)=true) (ok : s.pass=true) (q : ℕ) (lo : s.first ≤ q) (hi : q ≤ s.last) : Reach 7 q := by
  apply band s.tiles s.exception backup legal _ lo hi
  have eq := of_decide_eq_true ok
  change layers s.first (s.last+1-s.first) s.tiles ||| rescue s.first s.exception=mask (s.last+1-s.first) at eq
  rwa [layers_eq width (lo.trans hi) legal] at eq
end PrimeFourthCover.Seven

