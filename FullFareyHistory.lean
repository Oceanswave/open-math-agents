import DescendantFloorConstraints
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem earlier_paths {c:ℝ} (fl:floorBound c) {b h:ℕ} (s:Bool) (w:inner b h)
    (ord:orderedRow (b+1)) (sg:0<signedDisp b h s) (p:List Bool) (k i:ℕ)
    (room:k+p.length+1≤b+1) (lo:13*2^k≤ i) (hi:i<14*2^k):
    (atPath (vectorAt b h (5+k) i s) (vectorAt b h (5+k) (i+1) s) p).good c (z b h s) (mass b h):=by
  induction p generalizing k i with
  | nil=>
    dsimp only [atPath];rw [←vector_younger,show 5+k+1=5+(k+1) by omega]
    apply ancestor_good fl s w ord sg (by simpa using room)
    · rw [pow_succ];omega
    · rw [pow_succ];omega
  | cons bit p ih=>
    have l:13*2^(k+1)≤2*i:=by rw [pow_succ];omega
    have r:2*i+1<14*2^(k+1):=by rw [pow_succ];omega
    simp only [List.length_cons] at room
    have age:(k+1)+p.length+1≤b+1:=by omega
    have v:=vector_even b h (5+k) i s
    have w':=vector_even b h (5+k) (i+1) s
    have m:=vector_younger b h (5+k) i s
    rw [show 5+k+1=5+(k+1) by omega] at v w' m
    cases bit
    · dsimp only [atPath];rw [←m,←v]
      exact ih (k+1) (2*i) age l (by omega)
    · dsimp only [atPath];rw [←m,←w']
      exact (show 2*i+1+1=2*(i+1) by omega) ▸ ih (k+1) (2*i+1) age (by omega) r

def boxTests (c z M:ℝ) (age:ℕ) (L R:AncestorVector):Prop:=∀p:List Bool,
  (atPath L R p).absGood c z M ∧ (p.length<age → (atPath L R p).good c z M)

def fullHistory (c z M:ℝ):ℕ→ℕ→AncestorVector→AncestorVector→Prop
  | 0,k,L,R=>L.good c z M ∧ R.good c z M ∧ boxTests c z M k L R
  | n+1,k,L,R=>L.good c z M ∧ R.good c z M ∧ boxTests c z M k L R ∧
     (fullHistory c z M n (k+1) (L.older R) R ∨ fullHistory c z M n (k+1) L (R.older L))

theorem full_history_swap {c z M:ℝ} (n k:ℕ) (L R:AncestorVector):
    fullHistory c z M n k L R → fullHistory c z M n k R L:=by
  have flip (q:ℕ) (A B:AncestorVector) (H:boxTests c z M q A B):boxTests c z M q B A:=by
    intro p
    have h:=H (p.map (!·))
    rw [mirror_path p] at h
    simpa only [List.length_map] using h
  induction n generalizing k L R with
  | zero=>rintro ⟨l,r,v⟩;exact ⟨r,l,flip _ _ _ v⟩
  | succ n ih=>
    rintro ⟨l,r,v,x|y⟩
    · exact ⟨r,l,flip _ _ _ v,Or.inr (ih _ _ _ x)⟩
    · exact ⟨r,l,flip _ _ _ v,Or.inl (ih _ _ _ y)⟩

theorem full_actual {c:ℝ} (fl:floorBound c) {b h:ℕ} (s:Bool) (w:inner b h)
    (ord:orderedRow (b+1)) (sg:0<signedDisp b h s) (n k i age:ℕ)
    (room:n≤k) (time_:k+age=b+1) (lo:13*2^k≤ i) (hi:i<14*2^k):
    fullHistory c (z b h s) (mass b h) n age (vectorAt b h (5+k) i s) (vectorAt b h (5+k) (i+1) s):=by
  have L:=ancestor_good fl s w ord sg (by omega : k≤b+1) lo hi.le
  have R:=ancestor_good fl s w ord sg (by omega : k≤b+1) (by omega : 13*2^k≤ i+1) (by omega : i+1≤14*2^k)
  have V:boxTests c (z b h s) (mass b h) age (vectorAt b h (5+k) i s) (vectorAt b h (5+k) (i+1) s):=
    fun p=>⟨all_descendants fl b h k i s lo hi p,fun earlier=>earlier_paths fl s w ord sg p k i (by omega) lo hi⟩
  cases n with
  | zero=>exact ⟨L,R,V⟩
  | succ n=>
    refine ⟨L,R,V,?_⟩
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    let v:=i/2
    rw [pow_succ] at lo hi
    have l:13*2^k≤v:=by dsimp [v];omega
    have r:v<14*2^k:=by dsimp [v];omega
    have a:k+(age+1)=b+1:=by omega
    have prev:=full_actual fl s w ord sg n k v (age+1) (by omega) a l r
    obtain e|e:=Nat.mod_two_eq_zero_or_one i
    · have eq:i=2*v:=by dsimp [v];omega
      right;rw [show 5+k.succ=(5+k)+1 by omega,eq,vector_even,(vector_parent b h (5+k) v s).1];exact prev
    · have eq:i=2*v+1:=by dsimp [v];omega
      left;rw [show 5+k.succ=(5+k)+1 by omega,eq,show 2*v+1+1=2*(v+1) by omega,vector_even,(vector_parent b h (5+k) v s).2];exact prev
termination_by n
#print axioms earlier_paths
#print axioms full_actual
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

