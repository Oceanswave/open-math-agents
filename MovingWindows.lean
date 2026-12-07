import MovingBands
namespace PrimeFourthCover.Moving
open PrimeFourthRows PrimeFourthBand PrimeFourthChunks PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows Finset
def hull (N K lo hi i j : ℕ) : ℕ×ℕ :=
  let B:=Compact.base
  let r:=K-j
  if i<j ∨ K<j ∨ N-i<r then (0,0) else
    let L:=max (B j) (lo-(B N-B (N-r)))
    let R:=min (B i-B (i-j)+1) (hi-(B (i+r)-B i))
    (L,R-L)
def plan (N K lo hi : ℕ) : List Step :=
  (primeList.take N).zipIdx.map fun (p,i) =>
    (W p,(List.range (min (i+1) K+1)).map (hull N K lo hi (i+1)))
def finalWord (N K lo hi : ℕ) := fetch ((plan N K lo hi).foldl advance start) K
def marks (lo : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun q rest => (1 <<< (q-lo)) ||| rest) 0

private theorem marks_spec (xs : List ℕ) (lo i : ℕ) (h : (marks lo xs).testBit i=true) :
    ∃ z ∈ xs,z-lo=i := by
  induction xs with
  | nil => simp [marks] at h
  | cons z xs ih =>
    change ((1 <<< (z-lo)) ||| marks lo xs).testBit i=true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|tail
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
      exact ⟨z,by simp,by omega⟩
    · obtain ⟨t,mem,ht⟩ := ih tail;exact ⟨t,by simp [mem],ht⟩

theorem positive {N K lo hi q : ℕ} (pos : (finalWord N K lo hi).1=lo)
    (weights : ((plan N K lo hi).map Prod.fst).reverse=(Mirror.ps N).map W)
    (nd : (Mirror.ps N).Nodup) (sub : (Mirror.ps N).toFinset⊆primes.toFinset)
    (hit : (finalWord N K lo hi).2.testBit (q-lo)=true) (low : lo ≤ q) : Reach K q := by
  have h:=completed (plan N K lo hi) K (q-lo) hit
  change (whole ((plan N K lo hi).map Prod.fst).reverse K).testBit ((finalWord N K lo hi).1+(q-lo))=true at h
  rw [pos,Nat.add_sub_of_le low,weights] at h
  have spec := row_spec q (Mirror.ps N) nd K q le_rfl
  rw [rows_whole _ _ _ _ le_rfl] at spec
  obtain ⟨T,st,card,wt⟩ := spec.mp h
  exact ⟨T,st.trans sub,card,wt⟩

theorem band {N K lo hi : ℕ} {bad : List ℕ} (pos : (finalWord N K lo hi).1=lo)
    (weights : ((plan N K lo hi).map Prod.fst).reverse=(Mirror.ps N).map W)
    (nd : (Mirror.ps N).Nodup) (sub : (Mirror.ps N).toFinset⊆primes.toFinset)
    (above : ∀ z∈bad,lo ≤ z)
    (mask : (finalWord N K lo hi).2 ||| marks lo bad=(1 <<< (hi-lo))-1)
    (q : ℕ) (l : lo ≤ q) (r : q < hi) : Reach K q ∨ q∈bad := by
  have hit := congrArg (fun w : ℕ => w.testBit (q-lo)) mask
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show q-lo < hi-lo by omega),Bool.or_eq_true] at hit
  rcases hit with good|extra
  · exact Or.inl (positive pos weights nd sub good l)
  · obtain ⟨t,ht,v⟩ := marks_spec _ _ _ extra
    have high:=above _ ht
    exact Or.inr ((show t=q by omega) ▸ ht)
end PrimeFourthCover.Moving
