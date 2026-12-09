import SignedWalkCertificate
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def SymbolicAncestor.younger (l r:SymbolicAncestor):SymbolicAncestor:=
  ⟨l.a+r.a,l.h+r.h,(l.j+r.j)/2⟩
noncomputable def AncestorVector.younger (l r:AncestorVector):AncestorVector:=
  ⟨l.u+r.u,l.h+r.h,(l.j+r.j)/2⟩

theorem eval_younger (l r:SymbolicAncestor) (θ:ℝ):
    (l.younger r).eval θ=(l.eval θ).younger (r.eval θ):=by
  unfold SymbolicAncestor.younger AncestorVector.younger SymbolicAncestor.eval
  push_cast;congr 1 <;> ring

theorem vector_younger (b h r i:ℕ) (s:Bool):
    vectorAt b h (r+1) (2*i+1) s=(vectorAt b h r i s).younger (vectorAt b h r (i+1) s):=by
  obtain ⟨u,H,j⟩:=odd_coordinates b h r i s
  have J:=eq_div_iff (by norm_num : (2:ℝ)≠0) |>.mpr (by linarith only [j] :
    relativeIndex b h (r+1) (2*i+1) s*2=relativeIndex b h r i s+relativeIndex b h r (i+1) s)
  simp only [vectorAt,AncestorVector.younger,u,H,J]

noncomputable def atPath (l r:AncestorVector):List Bool→AncestorVector
  | []=>l.younger r
  | false::p=>atPath l (l.younger r) p
  | true::p=>atPath (l.younger r) r p

def symPath (l r:SymbolicAncestor):List Bool→SymbolicAncestor
  | []=>l.younger r
  | false::p=>symPath l (l.younger r) p
  | true::p=>symPath (l.younger r) r p

theorem eval_path (p:List Bool) (l r:SymbolicAncestor) (θ:ℝ):
    (symPath l r p).eval θ=atPath (l.eval θ) (r.eval θ) p:=by
  induction p generalizing l r with
  | nil=>exact eval_younger ..
  | cons bit p ih=>cases bit <;> simp only [symPath,atPath,ih,eval_younger]

def AncestorVector.absGood (c z M:ℝ) (v:AncestorVector):Prop:=0<v.u ∧ c≤|v.u^2*(z+v.j*M)-v.h*v.u|

theorem all_descendants {c:ℝ} (floor_:floorBound c) (b h k i:ℕ) (s:Bool)
    (lo:13*2^k≤ i) (hi:i<14*2^k) (p:List Bool):
    (atPath (vectorAt b h (5+k) i s) (vectorAt b h (5+k) (i+1) s) p).absGood c (z b h s) (mass b h):=by
  induction p generalizing k i with
  | nil=>
    dsimp only [atPath]
    rw [←vector_younger,show 5+k+1=5+(k+1) by omega]
    refine ⟨div_pos (by exact_mod_cast positive (5+(k+1)) (2*i+1)) (by exact_mod_cast positive (level b) (anchor h)),?_⟩
    exact ancestor_floor floor_ b h (k+1) (2*i+1) s (by rw [pow_succ];omega) (by rw [pow_succ];omega)
  | cons bit p ih=>
    have l:13*2^(k+1)≤2*i:=by rw [pow_succ];omega
    have r:2*i+1<14*2^(k+1):=by rw [pow_succ];omega
    have v:=vector_even b h (5+k) i s
    have w:=vector_even b h (5+k) (i+1) s
    have m:=vector_younger b h (5+k) i s
    rw [show 5+k+1=5+(k+1) by omega] at v w m
    cases bit
    · dsimp only [atPath]
      rw [←m,←v]
      exact ih (k+1) (2*i) l (by omega)
    · dsimp only [atPath]
      rw [←m,←w]
      exact (show 2*i+1+1=2*(i+1) by omega) ▸ ih (k+1) (2*i+1) (by omega) r

theorem mirror_path (p:List Bool) (l r:AncestorVector):atPath r l (p.map (!·))=atPath l r p:=by
  have swap (a b:AncestorVector):a.younger b=b.younger a:=by simp [AncestorVector.younger,add_comm]
  induction p generalizing l r with
  | nil=>exact swap ..
  | cons b p ih=>cases b <;> simp only [List.map_cons,Bool.not_true,Bool.not_false,atPath,swap r l,ih]

def forwardData (c θ z M:ℝ):Prop:=∀p:List Bool,
  ((symPath ⟨1,-1,-1⟩ ⟨0,1,1⟩ p).eval θ).absGood c z M

theorem forward_at_birth {c:ℝ} (floor_:floorBound c) {b h:ℕ} (s:Bool) (w:inner b h):
    forwardData c (θ b h s) (z b h s) (mass b h):=by
  intro p
  rw [eval_path]
  obtain ⟨L,R⟩:=parent_vectors w s
  obtain ⟨low,high⟩:=w
  rw [pow_succ] at low high
  have lo:13*2^b≤h:=by omega
  have hi:h<14*2^b:=by omega
  have conv (θ:ℝ):((⟨1,-1,-1⟩:SymbolicAncestor).eval θ)=⟨1-θ,-1,-1⟩ ∧ ((⟨0,1,1⟩:SymbolicAncestor).eval θ)=⟨θ,1,1⟩:=by simp [SymbolicAncestor.eval,sub_eq_add_neg]
  rw [(conv _).1,(conv _).2]
  cases s
  · rw [←L,←R]
    change (atPath (vectorAt b h (5+b) (h+1) false) (vectorAt b h (5+b) h false) p).absGood _ _ _
    rw [←mirror_path p]
    exact all_descendants floor_ b h b h false lo hi (p.map (!·))
  · rw [←L,←R];exact all_descendants floor_ b h b h true lo hi p
#print axioms all_descendants
#print axioms forward_at_birth
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

