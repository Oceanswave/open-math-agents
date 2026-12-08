import OrderedAncestorCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

structure AncestorVector where
  u:ℝ
  h:ℝ
  j:ℝ

noncomputable def vectorAt (b h r i:ℕ) (s:Bool):AncestorVector:=
  ⟨relativeDen b h r i, relativeDet b h r i s, relativeIndex b h r i s⟩

def AncestorVector.older (x y:AncestorVector):AncestorVector:=
  ⟨x.u-y.u,x.h-y.h,2*x.j-y.j⟩

def AncestorVector.good (c z M:ℝ) (v:AncestorVector):Prop:=
  let E:=v.u^2*(z+v.j*M)-v.h*v.u
  0<v.u ∧ c ≤ |E| ∧ (0 ≤ v.j → c ≤ E)

def ancestorTrace (c z M:ℝ):ℕ→AncestorVector→AncestorVector→Prop
  | 0,L,R=> L.good c z M ∧ R.good c z M
  | n+1,L,R=> L.good c z M ∧ R.good c z M ∧
      (ancestorTrace c z M n (L.older R) R ∨ ancestorTrace c z M n L (R.older L))

theorem trace_swap {c z M:ℝ} {L R:AncestorVector} (n:ℕ):
    ancestorTrace c z M n L R → ancestorTrace c z M n R L:=by
  induction n generalizing L R with
  | zero=>exact fun h=>⟨h.2,h.1⟩
  | succ n ih=>
    rintro ⟨l,r,a|a⟩
    · exact ⟨r,l,Or.inr (ih a)⟩
    · exact ⟨r,l,Or.inl (ih a)⟩

theorem vector_even (b h r i:ℕ) (s:Bool):vectorAt b h (r+1) (2*i) s = vectorAt b h r i s:=by
  obtain ⟨u,H,j⟩:=even_coordinates b h r i s
  simp only [vectorAt,u,H,j]

theorem vector_parent (b h r i:ℕ) (s:Bool):
    (vectorAt b h (r+1) (2*i+1) s).older (vectorAt b h r i s)=vectorAt b h r (i+1) s ∧
    (vectorAt b h (r+1) (2*i+1) s).older (vectorAt b h r (i+1) s)=vectorAt b h r i s:=by
  obtain ⟨u,H,j⟩:=odd_coordinates b h r i s
  simp only [vectorAt,AncestorVector.older,u,H,j,add_sub_cancel_left,add_sub_cancel_right,and_self]

theorem ancestor_good {c:ℝ} (floor_:floorBound c) {b h k i:ℕ} (s:Bool) (w:inner b h)
    (ord:orderedRow (b+1)) (center:0<signedDisp b h s) (age:k ≤ b+1)
    (lo:13*2^k ≤ i) (hi:i ≤ 14*2^k):
    (vectorAt b h (5+k) i s).good c (z b h s) (mass b h):=by
  have du:(0:ℝ)<den (5+k) i:=by exact_mod_cast positive (5+k) i
  have qu:(0:ℝ)<qden b h:=by exact_mod_cast positive (level b) (anchor h)
  obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le age
  exact ⟨div_pos du qu,ancestor_floor floor_ b h k i s lo hi,
    ancestor_oriented_floor floor_ s w ord center eq.symm lo hi⟩

theorem actual_trace {c:ℝ} (floor_:floorBound c) {b h:ℕ} (s:Bool) (w:inner b h)
    (ord:orderedRow (b+1)) (center:0<signedDisp b h s) {n k i:ℕ} (room:n ≤ k)
    (age:k ≤ b+1) (lo:13*2^k ≤ i) (hi:i < 14*2^k):
    ancestorTrace c (z b h s) (mass b h) n (vectorAt b h (5+k) i s) (vectorAt b h (5+k) (i+1) s):=by
  induction n generalizing k i with
  | zero=>exact ⟨ancestor_good floor_ s w ord center age lo hi.le,
      ancestor_good floor_ s w ord center age (by omega) (by omega)⟩
  | succ n ih=>
    refine ⟨ancestor_good floor_ s w ord center age lo hi.le,
      ancestor_good floor_ s w ord center age (by omega) (by omega),?_⟩
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    let v:=i/2
    rw [pow_succ] at lo hi
    have l:13*2^k ≤ v:=by dsimp[v];omega
    have r:v < 14*2^k:=by dsimp[v];omega
    have prev:=ih (k:=k) (i:=v) (by omega) (by omega) l r
    obtain e|e:=Nat.mod_two_eq_zero_or_one i
    · have eq:i=2*v:=by dsimp[v];omega
      right
      rw [show 5+k.succ=(5+k)+1 by omega,eq,vector_even,(vector_parent b h (5+k) v s).1]
      exact prev
    · have eq:i=2*v+1:=by dsimp[v];omega
      left
      rw [show 5+k.succ=(5+k)+1 by omega,show i+1=2*(v+1) by omega,vector_even,eq,(vector_parent b h (5+k) v s).2]
      exact prev

#print axioms vector_parent
#print axioms actual_trace
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

