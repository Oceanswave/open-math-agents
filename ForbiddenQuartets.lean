import ProjectiveRestriction
namespace MinkowskiProjective
open Set MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

def rationalPoint (w i : ℕ) : ℚ:=(vertex w i).1/(vertex w i).2
def rationalDyad (w i : ℕ) : ℚ:=(i:ℚ)/2^w
def samples (v : Four ℕ) (p : ℕ→ℚ) (shift : ℕ) := v.map (fun i=>p (i+shift))
def Separated {α} [LT α] (l h : Four α) := h.a<l.b ∧ h.b<l.c ∧ h.c<l.d
def Forbidden (w : ℕ) (v : Four ℕ) : Prop :=
  let l:=samples v (rationalPoint w) 0
  let h:=samples v (rationalPoint w) 1
  let L:=samples v (rationalDyad w) 0
  let H:=samples v (rationalDyad w) 1
  (v.a<2^w ∧ v.b<2^w ∧ v.c<2^w ∧ v.d<2^w) ∧ Separated l h ∧ Separated L H ∧
    (cross (MaxEnd l h)<cross (MinEnd L H) ∨ cross (MaxEnd L H)<cross (MinEnd l h))

instance (w : ℕ) (v : Four ℕ) : Decidable (Forbidden w v):=by unfold Forbidden Separated;infer_instance

def embed (v : Four ℚ) : Four ℝ:= v.map (fun q : ℚ=>(q:ℝ))
private theorem cast_cross (v : Four ℚ) : cross (embed v)=(cross v:ℚ):=by simp [cross,embed,Four.map]
private theorem cast_sep {l h : Four ℚ} (s : Separated l h) : Separated (embed l) (embed h):=by
  unfold Separated at *
  dsimp only [embed, Four.map]
  exact ⟨by exact_mod_cast s.1,by exact_mod_cast s.2.1,by exact_mod_cast s.2.2⟩
private theorem by_sep {l h v : Four ℝ} (lo : Below l v) (hi : Below v h) (s : Separated l h) : Sorted v:=
  ⟨hi.1.trans_lt (s.1.trans_le lo.2.1),hi.2.1.trans_lt (s.2.1.trans_le lo.2.2.1),hi.2.2.1.trans_lt (s.2.2.trans_le lo.2.2.2)⟩

theorem forbids {w : ℕ} {q : Four ℕ} (bad : Forbidden w q) {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) :
    ¬ (Occupied f n j w q.a ∧ Occupied f n j w q.b ∧ Occupied f n j w q.c ∧ Occupied f n j w q.d) := by
  let l:=samples q (rationalPoint w) 0
  let h:=samples q (rationalPoint w) 1
  let L:=samples q (rationalDyad w) 0
  let H:=samples q (rationalDyad w) 1
  obtain ⟨⟨a,b,c,d⟩,s,t,skip⟩:=bad
  obtain ⟨A,B,C,D,all⟩:=common_transform hf n j w
  rintro ⟨oa,ob,oc,od⟩
  obtain ⟨u1,y1,a1,b1,c1,d1,p1,z1⟩:=all _ a oa
  obtain ⟨u2,y2,a2,b2,c2,d2,p2,z2⟩:=all _ b ob
  obtain ⟨u3,y3,a3,b3,c3,d3,p3,z3⟩:=all _ c oc
  obtain ⟨u4,y4,a4,b4,c4,d4,p4,z4⟩:=all _ d od
  let u : Four ℝ:=⟨u1,u2,u3,u4⟩
  let y : Four ℝ:=⟨y1,y2,y3,y4⟩
  have xlow : Below (embed l) u:=by simpa [Below,embed,l,samples,Four.map,u,rationalPoint,point] using And.intro a1 (And.intro a2 (And.intro a3 a4))
  have xhigh : Below u (embed h):=by simpa [Below,embed,h,samples,Four.map,u,rationalPoint,point] using And.intro b1 (And.intro b2 (And.intro b3 b4))
  have ylow : Below (embed L) y:=by simpa [Below,embed,L,samples,Four.map,y,rationalDyad] using And.intro c1 (And.intro c2 (And.intro c3 c4))
  have yhigh : Below y (embed H):=by simpa [Below,embed,H,samples,Four.map,y,rationalDyad] using And.intro d1 (And.intro d2 (And.intro d3 d4))
  have sx : Separated (embed l) (embed h):=cast_sep s
  have sy : Separated (embed L) (embed H):=cast_sep t
  have e:=projective_cross (u:=u) (y:=y) z1 z2 z3 z4 p1 p2 p3 p4 (by_sep xlow xhigh sx) (by_sep ylow yhigh sy)
  obtain ⟨xmin,xmax⟩:=cross_bounds xlow xhigh sx
  obtain ⟨ymin,ymax⟩:=cross_bounds ylow yhigh sy
  change cross (embed (MinEnd l h))≤cross u at xmin
  change cross u≤cross (embed (MaxEnd l h)) at xmax
  change cross (embed (MinEnd L H))≤cross y at ymin
  change cross y≤cross (embed (MaxEnd L H)) at ymax
  rw [cast_cross] at xmin xmax ymin ymax
  change cross (MaxEnd l h)<cross (MinEnd L H) ∨ cross (MaxEnd L H)<cross (MinEnd l h) at skip
  rcases skip with xy|yx
  · exact (not_lt_of_ge (ymin.trans (e ▸ xmax))) (by exact_mod_cast xy)
  · exact (not_lt_of_ge (xmin.trans (e.symm ▸ ymax))) (by exact_mod_cast yx)
#print axioms forbids
end MinkowskiProjective

