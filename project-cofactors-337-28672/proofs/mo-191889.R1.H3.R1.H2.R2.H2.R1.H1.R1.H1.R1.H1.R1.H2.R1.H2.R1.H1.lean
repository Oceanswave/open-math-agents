import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Exact primitive Gaussian charts and periodic quadratic-residue sieves exclude this interval of cofactors, using the descent of @wtho704. Credit: @Oceanswave. -/
/-! Several primitive Gaussian multipliers can have the same norm. This extends the Gaussian descent and grid test of @wtho704 to such cofactors. Credit: @Oceanswave. -/
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent OMA.R_mo_191889_R1_H3_R1.signed_coordinate OMA.R_mo_191889_R1_H3_R1.multiplier_primitive OMA.R_mo_191889_R1_H3_R1.not_four OMA.R_mo_191889_R1_H3_R1.prime_residue from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
open OMA.R_mo_191889_R1_H3_R1
def options (t : ℤ × ℤ) : List (ℤ × ℤ) := [(-t.1,t.2),(t.1,-t.2),(-t.1,-t.2),(t.1,t.2)]
def Exhaust (k h : ℕ) (ts : List (ℤ × ℤ)) : Prop :=
  ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
    e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
    ts.any (fun t => decide ((e^2-f^2,2*e*f)∈options t))=true
instance (k h : ℕ) (ts : List (ℤ × ℤ)) : Decidable (Exhaust k h ts) := by unfold Exhaust;infer_instance

theorem charts (k h : ℕ) (ts : List (ℤ × ℤ)) (pos : 0<k) (hp : 0<h) (bound : (k:ℤ)<(h:ℤ)^2) (forms : Exhaust k h ts)
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ t ∈ ts, ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-t.1)*(m^3-3*m*n^2)-t.2*(3*m^2*n-n^3) ∧
      Y^2=t.2*(m^3-3*m*n^2)-t.1*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := OMA.R_mo_191889_R1_H3_R1.powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  obtain ⟨⟨A,D⟩,mem,test⟩ := List.any_eq_true.mp (choices qr (OMA.R_mo_191889_R1_H3_R1.multiplier_primitive hc xx yy))
  refine ⟨(A,D),mem,?_⟩
  have candidates := of_decide_eq_true test
  simp only [options] at candidates
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

def Empty (B : ℕ) (A D : ℤ) : Prop :=
  ∀ {b : ℕ}, b≤B → b%2=1 → b%3≠0 → ∀ m n X Y : ℤ,
    m^2+n^2=(b:ℤ) → X.natAbs.Coprime Y.natAbs →
    X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
    Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → False

theorem empty_grid (B width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧ 2*(origin:ℤ)=48*(width:ℤ))
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    : Empty B A D := by
  intro b bound odd unit m n X Y bn xy ex ey
  obtain ⟨op,bo,omod,wide⟩ := dims
  have cs := residues odd unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj

theorem exclude (k B h : ℕ) (ts : List (ℤ × ℤ)) (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2)
    (forms : Exhaust k h ts) (none : ∀ t ∈ ts, Empty B t.1 t.2)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (OMA.R_mo_191889_R1_H3_R1.not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (OMA.R_mo_191889_R1_H3_R1.prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨t,mem,m,n,X,Y,bn,xy,ex,ey⟩ := charts k h ts dims.1 dims.2.1 dims.2.2 forms odd cop he
  exact none t mem bound (Nat.odd_iff.mp odd) unit m n X Y bn xy ex ey
end PowerfulCofactorCharts
/-! A single surviving lattice point in a modular sieve is excluded by its nonprimitive pair of square coordinates. The periodic sieve proof below adapts the earlier proof by @wtho704. -/
open private OMA.R_mo_191889_R1_H3_R1.extend_bits OMA.R_mo_191889_R1_H3_R1.sheet_bit OMA.R_mo_191889_R1_H3_R1.sparse_row_covers from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
theorem singleton_grid (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ)) (ec : ℤ×ℤ) (ei ej : ℕ)
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    let mask (c : ℤ×ℤ) (block : ℕ) := if c=ec ∧ ei/height=block then 1 <<< (width*(ei%height)+ej) else 0
    0<height → ej<width →
    (¬(F (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs.Coprime
      (G (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs) → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == mask c t)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane mask tall ejwidth bad good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := OMA.R_mo_191889_R1_H3_R1.sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply OMA.R_mo_191889_R1_H3_R1.extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := OMA.R_mo_191889_R1_H3_R1.sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      apply ih
      · simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  change (if c=ec ∧ ei/height=i/height then 1 <<< (width*(ei%height)+ej) else 0).testBit (width*r+j)=true at alive
  split at alive
  next witness =>
    obtain ⟨same,block⟩:=witness
    simp only [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at alive
    have col:=congrArg (fun z : ℕ => z%width) alive
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt ejwidth,Nat.mod_eq_of_lt hj] at col
    have bits : width*(ei%height)=width*r := by omega
    have rem : ei%height=r := Nat.eq_of_mul_eq_mul_left (by omega) bits
    have row : ei=i := by
      have ed:=Nat.mod_add_div ei height
      rw [block,rem] at ed
      exact ed.symm.trans split
    subst ec;subst ei;subst ej
    rw [←me,←ne,←ex,←ey,Int.natAbs_pow,Int.natAbs_pow] at bad
    exact bad ((cop.pow_left 2).pow_right 2)
  next => simp at alive
end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

def hasForm (ts : List (ℤ×ℤ)) (e f : ℤ) := ts.any fun t=>decide ((e^2-f^2,2*e*f)∈options t)

def rowsCover (k h : ℕ) (ts : List (ℤ×ℤ)) : Prop :=
  ∀ i : Fin (2*h+1), let e:=(i.val:ℤ)-h; let g:=Nat.sqrt (k-e.natAbs^2)
    e.natAbs^2+g^2=k → e.natAbs.Coprime g →
    hasForm ts e g=true ∧ hasForm ts e (-g)=true

instance (k h : ℕ) (ts : List (ℤ×ℤ)) : Decidable (rowsCover k h ts) := by unfold rowsCover;infer_instance

theorem exhaust_rows {k h : ℕ} {ts : List (ℤ×ℤ)} (all : rowsCover k h ts) : Exhaust k h ts := by
  intro i j
  let e:=(i.val:ℤ)-h
  let f:=(j.val:ℤ)-h
  change e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs → hasForm ts e f=true
  intro eq co
  have cast : (e.natAbs:ℤ)^2+(f.natAbs:ℤ)^2=k:=by simpa only [Int.natCast_natAbs,sq_abs] using eq
  have nat : e.natAbs^2+f.natAbs^2=k:=by exact_mod_cast cast
  have sub : k-e.natAbs^2=f.natAbs^2:=by omega
  have rows:=all i
  
  dsimp only at rows
  change (e.natAbs^2+_ = k → e.natAbs.Coprime _ → _) at rows
  rw [sub,show Nat.sqrt (f.natAbs^2)=f.natAbs by rw [pow_two,Nat.sqrt_eq]] at rows
  obtain ⟨pos,neg⟩:=rows nat co
  rcases le_or_gt 0 f with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using pos
  · simpa only [Int.natCast_natAbs,abs_of_neg hn,neg_neg] using neg

end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

theorem residue_eight {k : ℕ} (nz : k≠0) (allowed : ∀ p∈k.primeFactors,p%8=1) : k%8=1 := by
  have prod (xs : List ℕ) (allp : ∀ p∈xs,p%8=1) : xs.prod%8=1 := by
    induction xs with
    | nil=>decide
    | cons p ps ih=>rw [List.prod_cons,Nat.mul_mod,allp p (by simp),ih (fun a h=>allp a (by simp [h]))]
  have md:=prod k.primeFactorsList (fun p h=>allowed p (List.mem_toFinset.mpr h))
  rwa [Nat.prod_primeFactorsList nz] at md

def choices (base count : ℕ) (keys : List ℕ) (ws : Array ℕ) : Prop :=
  ∀ i : Fin count,let k:=8*(base+i.val)+1;let w:=ws[i.val]!;
    k∈keys ∨ (w.Prime ∧ w∣k ∧ w%8≠1)

theorem in_choices {base count k : ℕ} {keys : List ℕ} {ws : Array ℕ}
    (table : choices base count keys ws) (nz : k≠0) (lo : base≤k/8) (hi : k/8<base+count)
    (allowed : ∀ p∈k.primeFactors,p%8=1) : k∈keys := by
  let i : Fin count:=⟨k/8-base,by omega⟩
  have md:=residue_eight nz allowed
  have eq : 8*(base+i.val)+1=k:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with member|⟨prime,dv,bad⟩
  · exact member
  · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨prime,dv,nz⟩))).elim
end PowerfulCofactorCharts
open private OMA.R_mo_191889_R1_H3_R1.exclude_fixed_cofactor
  OMA.R_mo_191889_R1_H3_R1.cubic_classes OMA.R_mo_191889_R1_H3_R1.grid_sieve
  from OMAReductions.R_mo_191889_R1_H3_R1


namespace FusedCofactor1553Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10859009105 (-495) 1472 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 10859009105 4342 104208 (-495) 1472 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-495) 1472 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,9,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,8,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,8,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x120201400690224cf81012831004191c2800200a03419100304c2c0250237010222004080b40a4d310005c80c0160804f00501810017511842a083001246418200584448aa42118808d070602288e40240402313040412b002424705a3042102100402458cb0252504d084001082438e07400800a804251010840108382d4c90a880402d10000ad09010ac101121118000e023821042116cc80200481021a7120022084246689041611088280098106b4449804a9008121104461a0302006090c020011d88054054c00003211840ca8120c01943001160044280a98f08118324800388281a880868000c270d84d102158124038302404112019b84010016989604201c020aa40902100a604424800520bd0a01a089067000e006290c44484b02c0a14c3206901010210f210410800c74200229505221529019159880200135c600c1900281410a0042251002c4822320420104a83814196b2440002822c810005904268c0408102015141805c50582004b01c10234800038988d42001849a0840e002280448950451423d0601420224e1020100257c0450024c20e0568082190800608a415002601d4850446000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-495) 1472 4342 104208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1553Form23

namespace FusedCofactor1553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10859009105) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1553^2) : False := by
  apply PowerfulCofactorCharts.exclude 1553 10859009105 40 [(-495,1472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1553Form23.verified
end FusedCofactor1553

namespace FusedCofactor1601Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10640865321 (-1599) 80 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 10640865321 4300 103200 (-1599) 80 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1599) 80 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,8,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,7,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x1664400004b949012a9080404084500834c84580c046a200b03106116050102c101e24314101010882382114100528d01406c0a80680102905212120190220039952010040c1801601d0004088142b02c2a0840cc1280023c8180061406c00484501000511d8403010803400d3c2410d28a3044008a50c8cc1e103000101102101404415901210545e802d00180ee44030e0041011328900418aa2360c0444c8108120a320420301022210c0204c702800750014142c1421028c61858c00b00348c48441160300a21a2c04088292134802ac2380014005330009004d04000201a2a130320142400420930505825000028f0006005a0800ca1c0012bc1c00100488643281202028465908068c003888022104810404044a6822b4001a200100a6c0001008a22424486221a5a80041004d04c1030801800920082650208c04040a02684056099406cb10022100305125810264a00624210801a8090105004ac10aa23003203c42090aa110000201728c4143400b64200a4064050000009d60469a061413c004a2010811001c304884220601844641020026940034100444208230b8d25100010011e1a08810422b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1599) 80 4300 103200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1601Form1

namespace FusedCofactor1601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10640865321) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1601^2) : False := by
  apply PowerfulCofactorCharts.exclude 1601 10640865321 41 [(-1599,80)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1601Form1.verified
end FusedCofactor1601

namespace FusedCofactor1609Form3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10605564878 (-1591) 240 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 10605564878 4292 103008 (-1591) 240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1591) 240 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,8,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,8,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,7,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x1040028a10510000d09a918802008a0004000115404082010182030103040002441100089800c024104222432c606084048008410980900039008900428430c10000012000c70a82600042109200ca6024000202420240c010020900044009200490c0380000610020d0100c0080802807000001c2000041b0890000540069422300a00223400a404a4a0000012100540000142810a002086400c88001c840180400040a028180064480401984187000201a0081660901008814008005402110011c9820200120404882020440c844300d42008000251245c2081001ba0004104003500560010410002ec0040821d12452000080215806110980102020890102400a020c9c40044201100080140880404a3340802c0200070c10cc010091300040a0281000100c0509c000898013080002840a14000015004240000029290928016220028062214b001500004884c1000021c00000700a00808018040582004300000e01849002480110004820040181202120210012032980248421000320a8718002000000418610a10248804e000480c8410800901083031a61222104120180088800441120001060406020c040208101544000100028882008c4ac858000050428a001040003713e6940a59f23a),
      (67,7,7,3,0x359c281ba27ebc653,0x101c40099171905c80a25400050454002024002480024190282100424663916c814800108009434a320011c20b9022c30105502000810202e5880440101040106141491c12a0d938420102900516380780c419920020940020602c0522900d00e0200044200440a324102010408571554a2120200e4440b9ca14000d110e04e508400ac24da44008143f423131823001704290122000a0189151c265a0508800e2002440400584080da61679220405800db009608c204561406205b2602014d16801868dd10a06520290550f30052451c08256030d0b80801ae00901240a2004056006208030040c440241040958133010ca70a068040000a710204010cc010015908200014802024c2102404395d40b1282428080c5c180042120800020218a6831856988051300c809a4381299b80643527c4001010a00048c462800202424e9111190159300c402a88325420169890434064001810203840001405040a80805c02031400010c4042a0800441202003482200138c004a00091c000006002630095820a5e053039000a881a14030000a8801618d1420444902158048804440010813a020922102210a0030082c0018a058008202010084a20a884008f04712222401190e622305640068178900809490d33a0830590400082c098228020c0a06080000442700d27010c29a2021a83088b008280103f788008c1060a002184250461a0054a184d810080000133242442002687247912050350586a20030b52a2108000002c00e980e04a63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1591) 240 4292 103008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1609Form3

namespace FusedCofactor1609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10605564878) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1609^2) : False := by
  apply PowerfulCofactorCharts.exclude 1609 10605564878 41 [(-1591,240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1609Form3.verified
end FusedCofactor1609

namespace FusedCofactor1649Form7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10433356904 (-1551) 560 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 10433356904 4256 102144 (-1551) 560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1551) 560 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,8,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,8,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x64401050019101122ab04061008c68cc8460c4000040201120900014e0801052061400b04010280882bc21b880082c2c0004d0281ec1022581230224240360230040111248708016a0984170801a0a0ac700851089300108847d008140ac804ec5110015903910c0000a7400871000a10a22000812854d801100000a411010310048e784980094c05804600482862c001020881200141b060000a0580e0020481600208301ea0b80831a0040724e66090221030880051411068088010803320240c86401804400200a28a000090a9150642a0080001014378831080c06802021a90130b67142048671110917820400839dd012405a08315824035c848121100428208001007008c5880a028c81598018a50491224470ca20a1d00c9a61010192d20a10009a852651420010681840082424c1c21d01884029083455a20d84425a022050733c4036c204000000a840518140400204aca00c42a988108420c4030802185200699001022011b4020126885119840ac32100004006100019517056b402501004141601381248103018958a1281c444604b172794601430001330012020b01050250203e8a048901800000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1551) 560 4256 102144 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1649Form7

namespace FusedCofactor1649Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10433356904 (-399) 1600 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 10433356904 4256 102144 (-399) 1600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-399) 1600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,8,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,8,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x4c08407014220145c42113114402843004226680020044e001281140402000022458848605450851a44842882b0200000d1520490740814119606a004400d026024241606006049b488330025da0098314004508443580000a51c08010bae0520b10272022035808c0140a00329086040100034019500d00408100324900e18509470a02800d209084092020421060448224809040861940200811003080341802809100d807e022194407814128690528218280114200187600040408011c221a00012285004002821210354040031882814040883c0c048347c0800f26801094c00493a94a522100c0036040a9da99064004930102b1540a448040110b2280212c5058002006004553840a0814148a40332308d382084808278a0d3001a512652a8201611420208101a0800668300e024a0f4114a040a31f02106310462411803b088e008226023c440010100028d00880e01980601921318b6108480004c04144a40820080a242232104c001b1921902000274301088228a83270018506048100001ca1a0934208823488232890042123530393610c100022961ba00180c0234102a200208400b550bb800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-399) 1600 4256 102144 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1649Form25

namespace FusedCofactor1649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10433356904) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1649^2) : False := by
  apply PowerfulCofactorCharts.exclude 1649 10433356904 41 [(-1551,560),(-399,1600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor1649Form7.verified
  · exact FusedCofactor1649Form25.verified
end FusedCofactor1649

namespace FusedCofactor1657Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10399748310 (-935) 1368 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 10399748310 4250 102000 (-935) 1368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-935) 1368 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,8,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,8,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-935) 1368 4250 102000 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1657Form19

namespace FusedCofactor1657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10399748310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1657^2) : False := by
  apply PowerfulCofactorCharts.exclude 1657 10399748310 41 [(-935,1368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1657Form19.verified
end FusedCofactor1657

namespace FusedCofactor1681Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10300524959 (-1519) 720 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 10300524959 4230 101520 (-1519) 720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1519) 720 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,7,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,7,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0xb665120504c401230a000002430210a9d0580688414285a510910c116418082a1815a0d049800b40020a00444202204c348662a320011042050120a0b18201675102034000a30000438000040a1507000ca00541e1a85112060002640a480040080348848140407200990600838b818420b2552900954988c5ca80001c23200000014219100814409ee147021b2c2c0441e8020c003a13200e8aa11009406ec842852020a0080261404819c0802040600017b01404050499828ca003d492144261c400609827223208670402c20b90a985ac00804158010d054802480004061142200482040110c120820404125040008208d00010e010809c00205d2031320088e4218d24400d471402c400102a0022204080802444045840ec0200001140240021101a2a0008084025236e0a6420510300030109000921002200494204840400080e641c980a4a408268100918358b13c0200202114408800d0185e040608a8c14870066c00ca2250480002b50c00041060b2130479024001148408c20c0080730031584ce01800b008480400c20080028460940400c80c128000c0420410312d25166088800cb048000422b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1519) 720 4230 101520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1681Form9

namespace FusedCofactor1681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10300524959) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1681^2) : False := by
  apply PowerfulCofactorCharts.exclude 1681 10300524959 42 [(-1519,720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1681Form9.verified
end FusedCofactor1681

namespace FusedCofactor1697Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10235677790 (-1665) 328 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 10235677790 4216 101184 (-1665) 328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1665) 328 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,8,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,8,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,7,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x1001042005aa85dc0030180468205430860800114b0dd120084246a607269a104411a4411940902000039434111454193800c2832040004e8602111190826000d8c90c9481040101448430842400026020a03300c03242631680800146804407001044c047888000231208c01d84474081463e0420c621807012507a08a4041020341000cd0932954100b08a10104f141a60034a019918469c10426a7081410282914e282c001003002200802216450042449808158aa0522408153b5320c800d4a52910806001be4d002129800927e060241a3e04004063105028081100014109081aa02044340002450a0083b00020204008e1043050022840032203c0a0943482912201b00fc0443288018401a0c014120810c32804010021083022411240001a412108124048070c284a38501601a008102006494302008001a00ca0118028140065209058813901101ac14a381002175c0a002284221ac000066004bb401306320b03003024da454008801a04c0482483a040a08cb030560400001a2a402a28428d224214440000448b1090c02270009408a02008600844cd00040a2e2108988a20140981080e028440000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1665) 328 4216 101184 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1697Form4

namespace FusedCofactor1697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10235677790) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1697^2) : False := by
  apply PowerfulCofactorCharts.exclude 1697 10235677790 42 [(-1665,328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1697Form4.verified
end FusedCofactor1697

namespace FusedCofactor1721Form11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10140294951 (-1479) 880 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 10140294951 4196 100704 (-1479) 880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1479) 880 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,8,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,7,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x802320a048a66d210309000001431428211601a0b95009a20c22422968520b05a818541018880141000b4006546612c32044042120281082200130408ae680418d050708000314000b03000e0a8502000012228561e0a8014200125026400060080a04844b00401d1c1006099004ea40252a9341086038000153a31192a2610a00000013140e2877902281001005e0880d0d3605517004c85c003285084dd80a402220286401005040400180810040e6059920a020280de808a124af0014c5044e4190600238647410d0083984131a82010035a195080049004a82c200041200442886020808104120c220080b104100020a481000e404201c2002711004c8c04ba00a38ac00892c61044400540800234068808890040408402880000403702400151602210008265076c4a40210024203000302281429200440084900099c04000808480816410252501938100f2346b062400b0011022884040a0c54418081e860a44530036600e108000c2b50000482409e20c84d060800c10c4084a200007321a8c00ce010c008048403400620290621400100480c000520c04c00668a4b48c08204080004834c004445d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1479) 880 4196 100704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1721Form11

namespace FusedCofactor1721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10140294951) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1721^2) : False := by
  apply PowerfulCofactorCharts.exclude 1721 10140294951 42 [(-1479,880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1721Form11.verified
end FusedCofactor1721

namespace FusedCofactor1753Form27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 10016512954 (-295) 1728 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 10016512954 4172 100128 (-295) 1728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-295) 1728 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x101488001024e080002602400a440921100921042a0021263800002504104011010092005425011018000884c43000840242430462020000012902d0244310030000a021544194082010022605040c4021000b800814800d21018201809810060001422912c010160010800105503030105000410650104640100800001002a6129810190110042560000005aa8050060203800420060a1090101803300e001202002244e1000026000008063340198289060104221001002020706099020000106800a00086d20090210041045180122009708004182c40e002000401644003122116200000023442246001134010002003811a0c10008748022400c510410042048025b08002800b040000204c830702020040042210403048a0cc016630080000320000439122002024003806600c0404842830021000e020300500aad0000003521004404c040ca432a004000008040131040530410005040606055040008400340401a44a21400030040c80c020c0425800940800e8004201181050322004020814c115420280006004611205a04a400000202310612120108006119088000c0440521500248040440104105200000e3242002a1042480442481128012032000083920400089404000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-295) 1728 4172 100128 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1753Form27

namespace FusedCofactor1753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10016512954) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1753^2) : False := by
  apply PowerfulCofactorCharts.exclude 1753 10016512954 42 [(-295,1728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1753Form27.verified
end FusedCofactor1753

namespace FusedCofactor1777Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9926120640 (-1265) 1248 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 9926120640 4152 99648 (-1265) 1248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1265) 1248 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,8,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,8,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,7,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,7,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x3a1c18000311001aa094082520902ad0960840124000a0013189004411009422528020a402320838840422388000080c992a908813c1a505004a020a3510202010488813e0248822a01c0501c00a1829c5a18910100c0140943720038020901c44543011803298e020a87150008001a5088020882408c500e0840062011c90b10a02268008418400628064904a02092090d0081020821a0500980800760020801391440101ce090c151b0403188b26080224005c0a011016041480008f2a200080060c0190c50802420c60040248c15004c40040227022060a3109348480a1c8391010b03120068e18019193e00020c1594011e00809715803484980032104078044a08001e102011a0202b58801b0089414582100f20a22b04008dd4900849acb0240001841b2c0830131404c00048424428c1dc009104d82154122051242c8a2345020348024888820a0802ed0100006003204ad480c024142518120a055000380411248c019040081a8c3140200513c252143020000645a10200110513ab00400530c2114403a5238500020d08c00318408664d16a0164a90221012000520352845402122413c1060301800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1265) 1248 4152 99648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1777Form16

namespace FusedCofactor1777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9926120640) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1777^2) : False := by
  apply PowerfulCofactorCharts.exclude 1777 9926120640 43 [(-1265,1248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1777Form16.verified
end FusedCofactor1777

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table1537 : choices 192 32 [1553,1601,1609,1649,1657,1681,1697,1721,1753,1777] #[29,3,0,7,3,19,5,3,0,0,3,5,23,3,0,0,3,7,0,3,0,5,3,0,7,3,5,0,3,29,0,3] := by unfold choices; decide +kernel
theorem exclude1537to1793 {b k x y : ℕ} (lo : 1537≤k) (hi : k<1793) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table1537 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor1553.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1553^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10859009106^3*1553^2).trans z)) limit
  · apply FusedCofactor1601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10640865322^3*1601^2).trans z)) limit
  · apply FusedCofactor1609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10605564879^3*1609^2).trans z)) limit
  · apply FusedCofactor1649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10433356905^3*1649^2).trans z)) limit
  · apply FusedCofactor1657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10399748311^3*1657^2).trans z)) limit
  · apply FusedCofactor1681.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1681^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10300524960^3*1681^2).trans z)) limit
  · apply FusedCofactor1697.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1697^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10235677791^3*1697^2).trans z)) limit
  · apply FusedCofactor1721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10140294952^3*1721^2).trans z)) limit
  · apply FusedCofactor1753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤10016512955^3*1753^2).trans z)) limit
  · apply FusedCofactor1777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9926120641^3*1777^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor1801Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9837740424 (-649) 1680 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 9837740424 4134 99216 (-649) 1680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-649) 1680 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,8,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,7,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x70500623940104b0540046cc401288280530000822c30890144015348a0238100ca50b142408a8480200c1a1271b0000011591164001818500c48210980a8608c04090281620d22c10d0014285020308cc1481c801d0fa200328000452542118440028600b61408883003008428d0440024117164080b03465004c400c703880c00846781a130e04a1920082522249109600041d08a104cc0088a509202491c0905048438114004922f06084a2028045d1a1200122881481a000826100c5891d34811800a89121a82a0600508954484986682a1ac4120201118a041003302104a81680100670003417881064860c0008349434a19102d488088040002008d18423a1060c412000580a4d2010490d08661800d40167c0010490040061a42008b400ae0f420120694500088490396b12d0114203c6000422801008d062902c40020a303a21340650600b4500443ab006060484003900516c30893000a890241010050b00c811104312000888884c11587002404554019d280000021702531210014103e000c2211286c0961a1401a21098100061140062d12006c872001001a4821240e024c402050681804a014518130800385405820280107301a10100881ce654012900e7217041004500143105a023143004045e0018401183448990834400904407203140c684116111a80811088080058b7480a622600420808029439910548818c328406090149c509088201100000ca3174005644b4068d20021100370c658058000010aa8300000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-649) 1680 4134 99216 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1801Form24

namespace FusedCofactor1801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9837740424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1801^2) : False := by
  apply PowerfulCofactorCharts.exclude 1801 9837740424 43 [(-649,1680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1801Form24.verified
end FusedCofactor1801

namespace FusedCofactor1873Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9583981855 (-305) 1848 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 9583981855 4080 97920 (-305) 1848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-305) 1848 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,8,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,8,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,7,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x2c505800160e302218448144c046429082d2043400860223819e24501002a00a618600854b8108011a3207010021611cac6840058421842a55200138a050002a001e8e0012e2403410c0084042d1211316010d0892c40d220c8a1a20420d401009871002b2c820402c28891043428cc800412489048d418e20260461008b200813d04204c0d914010c00c8b042090d61a8200281288093810516803250082c402b3043820408024166ad5162204410c020c000605e07001b0228d300033a11038092002084961c80c860448104c8c48c066816402030677c0044200910000901d28d2c88085251c80414840420404722c40c1600536110870224110c0c2394030288100191c06363021e603820300c202142218586c8404042d4610228005600059128088a640c8aa110004c8d410289028120614d8010050862320d98042006a140283e950102518a4288800e80968514058021002a0409280de2e0640a140a019182724480004e409081842ca09d00450520056242480a25b809400901640a41944006290641020b80c9308902020e1210078242608ac041c6114044002d1a811a34400810104aa8ac29022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-305) 1848 4080 97920 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1873Form28

namespace FusedCofactor1873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9583981855) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1873^2) : False := by
  apply PowerfulCofactorCharts.exclude 1873 9583981855 44 [(-305,1848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1873Form28.verified
end FusedCofactor1873

namespace FusedCofactor1889Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9529787043 (-1311) 1360 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 9529787043 4068 97632 (-1311) 1360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1311) 1360 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,8,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,8,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,8,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1311) 1360 4068 97632 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1889Form17

namespace FusedCofactor1889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9529787043) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1889^2) : False := by
  apply PowerfulCofactorCharts.exclude 1889 9529787043 44 [(-1311,1360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1889Form17.verified
end FusedCofactor1889

namespace FusedCofactor1913Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9449913961 (-1785) 688 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 9449913961 4052 97248 (-1785) 688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1785) 688 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,8,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,8,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,7,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1785) 688 4052 97248 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1913Form8

namespace FusedCofactor1913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9449913961) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1913^2) : False := by
  apply PowerfulCofactorCharts.exclude 1913 9449913961 44 [(-1785,688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1913Form8.verified
end FusedCofactor1913

namespace FusedCofactor1921Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9423659621 (-1121) 1560 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 9423659621 4046 97104 (-1121) 1560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1121) 1560 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,8,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,7,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x12900224e6120095180194599608000080c10184c24104a1001144b012c30e008aa002100300c205841341b08844840307d28142100801b054084100080c8029900909a815d2000a0ad0a9814d080a051d085241006205310031830011000a41880040851e070442005805001560073b004989124a05a1b0140840898c900461012c65a0b81111b414047410481c11110448260110009484521c04a42dc6020440020498020162468201d145400a15c9100403a1b10260b864f00edc00a180021202e2231a112c609013093a335088040061240831462aa08066706180a600008101104505608012404142418001f02e39812088394010c08060810d260841010212101104248a448060122037012a011821165030640002006e0026428346100a98058b20ac14a02025072551404209380a1c580471064040601c06204029008834d617080a0c430344f1c300041a022204010320150a270319099a00000040ea52210c4020001010002a0805d8005c02101413800e07800040003512220005151b0024c22048136b1280a108020208c222a00a088c13799800ca28382008280a000a8a08434800420a08904844019102024342002048003224039a684fa0908a000b409049832ae0429450209ca0ce0024215108428214200a3004802c40029000c050829581cc98081441a9128321503a082512158104014300d8201201421103111261d801b510585101105008016620414c07908a050f43260c00009244b0401250400000d6d080000000000000000),
      (71,37,6,3,0x1164729716b1d977f,0xac10200ce1104a38d644d081082602a078d82183e2127480898c161a105322400ba068a02b230b94888411544a8c21402574a429048439002220418095201c014423a2110f2426040888856a48b934842024650c0580cdc918004610c3c241600088cec8720c0330800c29240082108091030d001805e100208c86040114908e2951851911035080813a920c074eb8604001008430415222182062e0c2c8311bd000560e23700022700ca004383cb920d0a8404408d611422000a80208109e010050250046002c08300566404052d6d06015042853430114158382c061346104308080428429801824e0c267142a031002016028315e0108020309cc2201490dd2608981b04980e0d484c008008a3911009026a225930068004a892e0053200496004c0a1045601c02900800898089006590002211910e042c036824029484e49d148aa01184e01247538a80001116025e86054088425000907002a872e482003885620109904080a498980240908812120040513008b6082016421d355e4000840048810249d801354055c0e21c00e0029014088a0e58000106240500a02043a810009984591671089624c9507104288b601512a50229011a0193c820b600858000550420140902300d0260a04a0480508010b400550a0bc08c1276005284900a1008423808c04c02808caa01148024402d241124006006877e04008d20c178f886081400c41e1223000904a0406b4029cd201864d0880004060300f2308080c00020c0460f03021628240408408a64040419632520823e00831502060a6410108a00110d2c002210c11164020b106022080090113400017020a440413045215a014800004043020094b1c180000000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0x216590098083810012012047a450c00010d2480840744804160503002841000405d12c86415100040018528104441008108e000dc406901010214014022061180009b8848268200a0cd63a00807040400a4000e448c2200084080860128002a00442848004004028b808401a358051062010900000c16088400242010a4480a40a1841005002500180020a201251503204384a0704801842102000944d0159000032080550400041281023172a000015240c103401210220a100012308400c850008491220082111000405024e0046f440200420080400a31299f00ba82862080e0320002084404005012800ca074104809ba28180000010902608082104230418184902402000130c80110258840040a00020a0001084600e06088089801383000843a548030c11108a000800a4190205c00610000046320b880a0201081110440416c20064504888905130021b4101104440840202808e826310000043001d0204c1280080028844418600952e1080060e400c88088303803108400028200028100108d204400986400020120490c0c106210420808320484000000c0a2ec8090417029800a4050010110820002603808230a0ae807cca4628010080210020117b10039205010004442080224490800509801086240004282204240160418125400002a7462040a4100010550082600004d405914800204210c009070290e102605452402282000c005200500410c2812809128402120010883418000048402304500d62c01080e8a0100100090a11002a000a403080810800221891380012801010700802e359828020b20908ec8000c430220140142040404b011d80038840804111040a50c0010004541309a45d01000410a00605034100917010809258400018512f10240240040e080c804d3420000000000000000000),
      (79,28,6,3,0x130b409e755186fd2f37,0xa420090034828040200c6412240008410200053f823ca490120804a906401c1081060410000882e40902a44500820a000857402405586630c10a09011c1041d14a931660480801d00100402120162a020180107200054c48041020430026441010310c408420026080600180db1f12802c108033116080524808100012200871482321d2818a1a0159215e211c010402ea05065808400201d300008b02232fc50242483110060b1200040009c8280920150e081010a02100a080309a090804801085028084218140410009048a0e005030004a100400a0043c90062208830a00850005c521550386c0808e50200005144401009a050224001186124000600b808845123503da12086702006204a70401d9a4c201c85d0345c20a0017192111562e230158800b08b0002800800244e292a0018040100020268003530614508bb58820890846c106d5d091000e102690c3142e0005603412ac8c8402200030820000c9d0756908470373060010c094804023002100468024e0c681a24520fc010580c420498042201060080396c8120e13062440212821c0093022102b0000082008391421649d8568810805002200104c03a82084148408a820080810c1220014240c8040400db42001f012e16120832c78112401313b08854215200c40c84a0440100044800020b30118901202081529308004200100303000000b014036a1043020141b12510b471c40b022109301240f1b800751060810d9c000000a840100bca4a2186c170010a90700441ea96203864220621151008f90b1d2048498d04e0088a10b0e1309a131140476842522810426044a86800561a73808082e42208262000004c40c1c4496601c499012420a300001028882840a0648040044714020104403103120c0654d1b684120a800380204d8000211003e5191530a6181280a830ac33124ca00112505039804d622282039340220942281a26a68694412000404002820ad804a4e0610a011000402c00793944b004010952805314858d7660006010889a310c000180a24050208222950102ad8cfa0210116007abc4001c40cb01100000000000000000000),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x188c1808900f60034e051c0404040e1104060403201302e102d2125a344006975462f400910a020116620020e800330001a020121212405080084242204000d0a8030087d0a14660c94208004100aa80650800007539814008a4c0339844f19ecaa08002884a020ac11056178601002624c3d04b041140c48c1a35f0430400920200a020048113140224022022085428000048200480e8002486020089d90b0507022112a41832021d2488341a126d0505110a0030081500200450280001342140010215080080002000001002cc35980065111223eb2089018d4a30a40188418040080002808c1e807030d18c2183052818400384104100041489611854a098880510d487e003ca2a0066630201882004b4435897852301344671cb2004143290604b96010394c3200aa6084a4425918320124a24438a3e4404c15680a0a5f5004107040c34000810004400c669130270100d184a4914022008200811240e2048542000010250204611200ca20427394b2540131002950a00c5780b426802c448ac1e04018a5063210e2900405008010460140e4020b19184853005913071362c0e10121819058288ad545400208c00c04010000a0a22802c28800002400980204b08ab80002fa347100c033610800200004400041824041c230210400042203400008440123210620e032e7a1100468d00340260432cb1d2048a043400148c41300030004411150a11209cc21251d0c05f04a0010006800200320045408041a0082480410005803001100218830c00040004040881262408019001252000840090405041828206000c30400081009800080814014a040528c0016003ba32818a1469083002290090002410c884802f807d3085b1801012014000414800004220800ef088408444c96558589541b0a834031d09126108c820200b1a82d0543935880d0b081090a02089400000400010090220a0400c898b60b20a4484128241158b086800b4a02244c8136ac22a83b60e5012a00303880000601180812490241801004140cb0002121084149600008045ca0400000000801083006801c0401510e0a2031544850199171018128a0a0000e000080c0cb144003027c48a34927231604f74c00200002d681087c0012001a001200200a210402202022006244a023040e822d00140e2fca0200300001088948888000000000000000000000),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0x4b603c960c0880a003408b24314522015412cd0034229007000004801192038d08090483686c84410388024662167548903102e2086802104080a5c20002a02884300110930363801000c040100018408412a16510071c1a0e98e071d080002a8802536181026f0744641a30400340a0299080c4300c86a07284c00622100231245c038000142720104505200118000080c040106940094501d00000985028c01100000c21410a08d084001a84a841b3006f059084904b0740424b00a91052372025405648928a0083149308000000b0a004071800e203851d4005468c0520069a0a41801101e24e41b10029305a62100a9624096802235201ca0800a020802082080da90102e0000101406a1a28c101140436006293c601054180a04004044024090280d8040a20142200028034880c8000e88510440012c400a10100203188120800105004402912148800c060003002180460280b0146110832344810a68280005b3a000000c1c00848c13422a04a8c5048120c32c0043360e2010000534200cc00124200488e492165c32023044424c2005081910090000581400140669063401008000a821822128140468e5084458cd800001d890a21780448d61088104c5140004006a24000808510fb02192e0850a2864150200611162404002000c0002330cb420c51258b268d245182169866200018102001012344430020541302285083a4c206f845080804122b001000145190408841589100f422848dc00000d98d1108538b10140a4220c28a8000804016304b301400140d000048044c0850021901110620261d34249388901212400198021650000402303661001a61824090518a942a21641890801c18000000e6d0000a0b28409162608543140680a03100c2006000301800894244a0110050400082408c6020040428011a4001104508b800098089600a00022140228100d80a04812011010010280c1504031a4a30036101440418a2c2b2140400003a0404ad8082082008202800829c025622003481234a804232d064a0046c13923c04400c1282cb0025018b150015c50e023800d70100286800000086494600028a489350152027625044a806921017069049084d07b0066c10a90ac0010858838414218000044018a050c800005c05148014b0401018080000c40025051040272140000e01d1246200422300090a702b09806118084ca02816001062c1311707b2040c3652008aa000085c7038cb82c1c70045342a410810c10040101800400e36064844006108a02a00021d2808100200b0823a0460489573423312008e041109b0b6090490858e024c400900000700422160059a415402251461268816002808818349e036924c3c46fd594a6afd88f0c8),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0x1081060818ba011620a10045140908a420522108050195980b400e3241500004a1023940144803040189104a188a4e10138404e102d4a386a4020092a2144082215814306a0cc4000882442f0e10024016da2d48a000c3200a16026082a509040c20f0c2020024a4c1090884541f00e220c1502400134c633034011806300060c0131a21818c2c40e22102929084450006420244096b0e2861c13040a854801048e29b7423d88602201016820e0410052e4c0b1c300aa00340363088031804d00290646a60800088c44412b83b584083d40942180212008098c11a10b00b1b88a5043210e20251d4000158389281e02c6c003906828060954188a498222d844280040d280a70340a000a52900920a82a8880518d7136482219424081d098100400b18422004210981331c02609284090a01ac0482904d11623509980804259880e5018858410a005202a8e0241a1503125145c404bc040a7128325233400142226f1829003780ac02c00026643a344030a480410020a185050280a1440829c5014230900a640048210b1204c8004c80b90c0d19058232a002a298b01c0049846816200301140c54814210835444201064a1285080a2d79600001044a25015e72409804813c200916a53501219860244981504408b0a035cc30a7444aa0002284e78015012e004d0a984880dc24c4e000c98e025320930a00702126ce408110542204850d12c812028404e811288002600144132089320386c20498a0346d8080ce080400890e1289b90839b18301434108072483006830000ac0da100d0440904003280f448124091780a600104811058042d81a800060b00609270084161c060c6ce084ec8a43848801008398080db16028c9021b0e00648826411400320008a440b9010a02409a4585090221504488139b2420700286482652038c9800391921d80890ca859003a405400f390a20002a911728619d6028688110540c912030cc2405652b448021e40900c81273d405229104000034f5a080850a42930402111560842140951814406002340b10c9009c068ca2a002a620d04c58180e8099000990246842090013280486214051ca08114280a05050c282004100928601162e1b320001a01a80f6004a0c7b222140016625260a4728101e9011d1452460542c12038aa0240028410d08c053808cd210088cc85623445904a0901ac0280810a483201c6640c8421002210c68010040c85c081214c2309364758c50088aa0a824804252800281607280a581000a150da220c9288c1548300a0b04e001b1a03c0a48e0d400015c520238426105288ec68068424418c808024200c214815e0850d6e0ea41111888000832b1104a005900c60088636016003a8061c68193a5004103820b4040220308de2176ca3890400950a810641c30a386b481120013000511084a4a04223811a18c0c22c6401830006300c401e06631964001205418223807815108848419292002021878218104852a08320342802618102895a2db4012004387a1120080011982b06140d4220811462a4802012b0e295a0439010c40439288c290448c010600914014e204290000541263801680cd4c05008422502128848145100428234402e8c08304087eb628b476067981b8b451b5e),
      (101,40,6,2,0x1391b7f0d30552a832c3fb6273,0x4430c006471043710e3000e801213402600100500d0b80581042042099001500166040581053204019c119044baa065910000c0040c00400c7b618098c09cc23094411a6d230e211040a2003c224004482804b180180081122814984002062154148201011866222c148a20514881a0c0020000546078808414113d404000c02130090808018a70080c13048802c23011041300c082924180ac106294104560230618602a200410500d546053a188c20665149312610012024000403402dea1431183058900800015c00c0a4e842044141e0008640cf00600000050a0210a380d4a8c120284127a905c77804c0080201375013211800035022208e70100500062201ab615965108128122510880043490e4914b40c40230404560c8220a14684061f112c001dd2821c82c94801c00009cc086100081094e4c8cc50806000801990552006012023514052922000c876044004984002054c501904831400c0a0002102000006e480242c281342022421924802ab0028e1804123cc00031108840206c11a450ba06a8418060501010160c005016c900c1233380328101446c02318468a1440800a90a0214014002a00a96840080820018387049400ee03014c0b65801480940086180801010ea2121299510d101c8521425502408500807130000044400008490e20c0c92a2001aaa12020098980208140414090011001021269050089038419480164304800c701480a0908083058c9188802030538914410300006408118023490017106e0092a0c0d4ca0404220182c503275420026004084328050921000e8100641792143200302c6500102c0058a1700200a003d04402045080423181836c0c0629942680000848240080194a5240d58125294c00801209080000b214ca30181b60c0c621008510201105e002802007428d001a0400531a0600261424f4130040b8004248500a61081003200215726051a0c022101029958182a4803b047400496200c40813000060411448e506020088c498d06080848280940718009061340094c10e04880504b242040044004814101408200c8c8020242aac0022a498182384908000111000006470080508120552142509c0458454ca42422b84040080c308014809400d3681940603b80149070e0c0020808010b4a802a001401420284a800811428b10c6201b114040a600e662418049b4050018340404050300c10ab02e8512c41b020108844600019e24100c38a006aa00924c2122021640a1a120093b000002042000281801460904c05195020010c9001103709800224a5014562024030025504cc008003008519899394840800430819c80001c00949a09c20a5dc001a447c3010b14282209835101062011816944938496100088452240a4084534d436ac02230005004073882220560000c4264057640200801900f71d04af2410a02418a9580e284202850000003007981308003c14110210b9281801d400008048d060c46142bda0160100012024004324649453302188c2e5031558050410022a030c306203510414a3041a80c124a081806410440621a008906418080728c00808480642018001015e441410808f03150000200182c089450228941a22330c4040209415423020010c940a2440800c00c6900a091001221e002281044238625b2c411486219c818c80c36f180100181001800044d302ae9104c41cc010265040d0103340054004c821021040d00e85805004003201642400b800638476104713001861100000000000000000000000000),
      (103,88,6,2,0x16380e9115bd964257768fe397,0x5003840e0532206104800180202110a00854830005400b1050008103862222bb7010a10c107168004010988440022c09118c00220985b01241800e0d02d1d40628ac001802740942c04840ec582200015ed8a510101001201001440020238002180c1e06810104814281010002314001928262004042a416891472881ac98014b1099003044233b000e148812b424c8467800082148002e3d18a0e08400800e20a804922054080084048000800111d65140c4112622a450c40000d001000003a201b0102800ae000e254080008401820104272690a5000200850212c089100440a18221020a0200a00800b30810004a91012a08480a92203004e63821b44041893e0104042090247b1316202a1247a38041412a008d2030108627dd000002003088270125080242120498704010163f42a880a06200805088401045524230222600227400483082024008885424061208802d209c1a094a010852d080c0b88a18c088002848008088068600000221449902482086043c840444901100501002a202408b5b6408f82804202228308100016f020988046000004474085060490004c024006242806108802348840001021004350c9440408930c684504b020a3840539601a4520240c103002210120044d50a09d010200960430d6e004044082260808045872240210852400843d20730220810f80c4942a04641a68c08050800b0749692600008904324200219020a415ea28182908a1204026300861a160600272421580cb1881048b0356c874002900190210e460ab003156b42c68e450020a01008f1530a8000820884200007084202c0e25d28820a3036828011218b06aa98436235201022010a0200508112808e1000c8a01c00280888c2081302c04212020b0017a8022285030401d40086053b10060c1510202030488d0248040206557d03081004480171049354a30420c8620004d12408c3789400eb00001000007b0d110410206000500265486044016050210a04057030a1d4504a15026044c80834e0940208200200240e055c080080001d202ca00c100100900558c010801012324300030c20d200380720000504085100b0004847114716122042d56004a00104a504211f000040313008080a00011455000c084bc8402112864a323021a40030641810ce1900140a12490220001a508020b342e604564881da0c02000410420084051842c8902820880900a49803136018814a2c90048d48328042412702f01c401893a09021914520e22c809c34004c299402814412130480049200500911054422ca02c620321c25048410719b004c02c1798a2b0004098d2693459804088f00046005100818b00ac2060c14024080601e1581008090730003121e0235510612002040902ff104281d2580f000007200060900400d352430044c8030141023c41ec8708a22080246c2003e000070202412490614000200a0c04300320d0400c0430004420123217008540193544c04420b428441204a44ad1d0128b2100058a2e81c20024ca114283680a024158418242384804d68a4026415b0820660a10005b1945240953a080a046322a590a02b00401325b420302837080885011314671004d0146078c005012002440c00c021083725211907004440000a80600c0240810010544202089028111c0e2206d002de2413710440c086008826c140c914c20b820a740281c8c70014c44643401085360406800410208425483100a20810708000112860230104e800405622580a093934180298968100e01800484240d204024023850004d2326421a980c0c015640461085544e8880404244a110887a29080000000000000000000000000),
      (107,29,6,2,0x27816ea9821633397be6a897e1b,0x10023c40108921894571b001080018c460400040d22810a414835c3500582c0c009b405408a002182700040840409240d17d4081440d4804046e230880006c81811142800832302405708cc006550490820002e05093114882292210e22048040316043100016a031626885290c1082100945a220086e08220232630480024e0a8439084089020b000c4b1309218140080116b04f94101008840604103308408b5145420030925c020c81211911028d111519102160ac000104084650c4a0058014040044045826e1a41192004404a024047c44840f2048488a341a0158648108210018a0012030e34c091181a9520088020421e1080d8418140808878812ba18890028002cd06428401a02188c06802800c283da1020470040341227303000c4892160015104116825082039303242a02044042060206c00c5200201b0818ec11408100f400304044488bc0e0a4281044200171d618c051304082a01808281112af202198420600e0003c080600802e208c3419700c09020719d22500052121502018180248840d0a817c0091841c0620003210400298449711241d085800090a922000684724ac00281106408804a89100804400f520c2e291460a208f22b140c00028491080020029c01806059c4115040332814274b6210c00350000a1082c1108878280502003724600202e0a0187257290091008884120b00141101c46061d6048840440052910082094061500106110a45f00c88208c0a8903840c663a8004060208a002454018350011c5131213021a0470200088404106cc830c2a41800c498130842ca2020a2190441010a704c022a0120920616a212868a08c180a79d200000081881551080e4403b40210a424904004d003111528101c02009246206400a001b04049152721582048230090400d5188005614d281207010d44280042a20f0022c0295c008100038d0221874906801a08c8040415ec4410b01080640a4a00d00e8a0530403108800889980248900599d01d10200286032100380a1218841f054801200182010b298881209c00a8013fc808182060200580408ac0240248eb0004a58622061129e80a014d028e000580030b2880112043207a3800026028943054202400c0118c8065929030428202cf010101300604c8852160020236001415a60492091c20070860090201500966f6c0204004214002a064008047008b6ac0584c1b04000112843854950981404480008a44002018c060f0067c6489285402498490001042381c288300594aa0481805580423000e310134208090003062b5140249804009491405c236088e100a02065200e88044880920dc240400d1591a00045201940c42404920e1080504186000310311ce4850094a0086e900210920202eb070102188542080036260982885111a00258a01b8a0805b2020046121401124c03d2087404098812208202185b024081030521110101039c84452155050808374205000142580815306124a16008204093901901022190805040111841b3805e09022890840600812829003107541a5100096c45366040001d812008412c8b612144109400022144a04888810024008345156d0710e8005430c08002049021e85241c8c0000c81501068a430412005047990190c00810aca0481001c090ce304118040eb4b20052002341800b20181ca180a712940089a2004100a10441871052008c940f018821109094b8421180874c8080080c0e4080524808000025624f700a401d130821062234a414006828080002251022a8225c0c4281161308c0621606054f010829a000411050871044b2202001c4542c90402c106023000900622ba202281528400072204005a824020c157560d04a00814001cc085122201136850461cc810aa8408520280249016a2380082201208d030148d0824402054808a90049e828788440100418424010028b03f624220819240c1a4000850f0c84062022a427816ea9821633397be6a897e1a),
      (109,25,6,2,0x1752639f4e85b003685cbe7192bb,0x4415300491e904412a9580012154a08a4901c0010d08095824012428465d4c03041089084022054717004900c0090058f8d294492121280340441404901932078510271dcc430c8002223084c220542010100a09e4502c242200c08723101cc851070428980400043403412d111a2000e006a04174554236440418045008224400803a396c8060031c18480003c42010880834544e029c06100140a874204966604860200520018e30082841d502410a1280462500688d800161220b29000032488050f044002462176015945c6013113002d10d20521001290e99013094008103880088078115427025015411b02064028448001402497060200098240c23010a0a30253009281104524822a1197220610c8033c0a023525c040045d809302c1856040a3072d0420005a60f4050b6099888788002001010082470244102518004d02094408c2009b000c0002212e7d2400708c8dcd3a21102120068a02b41858004d19163802c1a01021922c8182086281a00062480b90400c47e2043ab08140c24002d122b0700728483a841a094084140012021241803e0c40004414019cc082d80456332c80620a0c040a14a82316540280013ec00a5310144302100d20400044a09a5e8498403244c24420040c00eb01009822c000083d8d189c4c3217705200da18181012008146002060d818810084005790a180e18a020c1a81100654508039c485c1160000615080144008a12066ea4028000915832485110010116b012060b16010280000126330c5c06204204c2c6c02884500209004a0002bd470b4e4002520c102048c62065402030ec98204a261080000b200d1ac1e02002041148c519030081b688dc4b0c2460520004450c800253840290985400452444240526005c48200300d4a38150099a40420a142a164308d885102a0a309010010c60648025405a000ed20a01e0100212581b4046051441001a9020898060c917030101a0020005018c18c0138461e08a20201002a84b5121088510000910c5140014518448000450884245690aa00402022883c310e4018c18c050002002c0406074498300c88204ac0041145031016c0d24200403c02825b8002d01520093031840040482282a04508d8861342a142821012cc80540e295806002091d0032511211125100150c84a010e520009051100025031218691d88b6c080604c51894410200203c1ac58026a0000843229020c9b860201530221890204182520013968715ea000a900482005108a01b1a1902102301d186632400000a0403468302406b44040044509260d448000a012bb30242880114008543000034415091ce008515300440ac182028c780c284f5001080408c0d83020011408024040c0c2d8025077426191c8c58de080001a20c80406b8018100211219126010c90bd2c8291400102580420611404652801be4000a01534620a942810182823008a6635100da0819cc01411000118be00c124202400141081482c10aa090a700706a245a00121814086ae1023f1180104e809230002c0a30820c09a24c20402c1a00e344c59000d0c16a028b0024204422e59d8988700125f3a42200018006c82218811482059000c520411207120804040020008f088cc83685017032d0002105a7062810350c1a06480dd100101d25620281e600984302274c42a2092510440a480652162828406218120c80020307492014000910a0130206c415405207215440f0088008e040801486404c984a400425025845a0064464031d14d4037423120011078500892608004a6822434000d88b00523100a428412055c10a080638c0025000030903334902170a814004301cb03915160808840211e000090c1c6003009b4e2e00801122080510081011362155174102b00380022c645a4160161000100c8a107045089c046270818022121a0513c8280c040215022190862220009861199c720450f0264c0490141101600a42424914a58f8d00480180490074715022010848841060195d310a9240120d4808584001c049288291424000d4aa41104bc4900654113752639f4e85b003685cbe7192ba),
      (113,73,6,2,0x1a75e89ae2121f33e1211d645eb97,0x18a6e851a0b142eca3bdbc1983dbd783307b7b8a6e851a0b142eca3bda85d9477b783307b7b8a6e851a0b0dd0a3416285d9477b783307b7b8a660f6f714dd0a3416285d9477b78bb28ef6f0660f6f714dd0a341628214682c50bb28ef6f0660f6f714dc1edee29ba14682c50bb28ef6f06651dede0cc1edee29ba14682c50bb8d058a17651dede0cc1edee29ba15bdc537428d058a17651dede0cc1fbdbc1983dbdc537428d058a176500b142eca3bdbc1983dbdc537428db8a6e851a0b142eca3bdbc1983dbb783307b7b8a6e851a0b142eca3be285d9477b783307b7b8a6e851a0b4dd0a3416285d9477b783307b7b80660f6f714dd0a3416285d9477b78bb28ef6f0660f6f714dd0a34162ba14682c50bb28ef6f0660f6f714cc1edee29ba14682c50bb28ef6f06651dede0cc1edee29ba14682c50ba8d058a17651dede0cc1edee29ba3dbdc537428d058a17651dede0cc03bdbc1983dbdc537428d058a1765a0b142eca3bdbc1983dbdc537428fb8a6e851a0b142eca3bdbc1983dbb783307b7b8a6e851a0b142eca3b6285d9477b783307b7b8a6e851a014dd0a3416285d9477b783307b7bf0660f6f714dd0a3416285d9477b50bb28ef6f0660f6f714dd0a34163ba14682c50bb28ef6f0660f6f714cc1edee29ba14682c50bb28ef6f07651dede0cc1edee29ba14682c50828d058a17651dede0cc1edee29ba3dbdc537428d058a17651dede0cca3bdbc1983dbdc537428d058a1761a0b142eca3bdbc1983dbdc53742b7b8a6e851a0b142eca3bdbc1983d7b783307b7b8a6e851a0b142eca316285d9477b783307b7b8a6e851a714dd0a3416285d9477b783307b7af0660f6f714dd0a3416285d9477a50bb28ef6f0660f6f714dd0a34169ba14682c50bb28ef6f0660f6f710cc1edee29ba14682c50bb28ef6f17651dede0cc1edee29ba14682c51428d058a17651dede0cc1edee29b83dbdc537428d058a17651dede0cca3bdbc1983dbdc537428d058a1751a0b142eca3bdbc1983dbdc53743b7b8a6e851a0b142eca3bdbc198377b783307b7b8a6e851a0b142eca416285d9477b783307b7b8a6e851b714dd0a3416285d9477b783307b76f0660f6f714dd0a3416285d9477c50bb28ef6f0660f6f714dd0a34129ba14682c50bb28ef6f0660f6f720cc1edee29ba14682c50bb28ef6e17651dede0cc1edee29ba14682c57428d058a17651dede0cc1edee29983dbdc537428d058a17651dede0eca3bdbc1983dbdc537428d058a1651a0b142eca3bdbc1983dbdc53747b7b8a6e851a0b142eca3bdbc198477b783307b7b8a6e851a0b142ecb416285d9477b783307b7b8a6e850f714dd0a3416285d9477b783307bf6f0660f6f714dd0a3416285d9472c50bb28ef6f0660f6f714dd0a34229ba14682c50bb28ef6f0660f6f7e0cc1edee29ba14682c50bb28ef6a17651dede0cc1edee29ba14682c37428d058a17651dede0cc1edee29983dbdc537428d058a17651dede0eca3bdbc1983dbdc537428d058a1851a0b142eca3bdbc1983dbdc53707b7b8a6e851a0b142eca3bdbc199477b783307b7b8a6e851a0b142ec3416285d9477b783307b7b8a6e856f714dd0a3416285d9477b783307ef6f0660f6f714dd0a3416285d9442c50bb28ef6f0660f6f714dd0a34e29ba14682c50bb28ef6f0660f6fde0cc1edee29ba14682c50bb28ef0a17651dede0cc1edee29ba14682d37428d058a17651dede0cc1edee21983dbdc537428d058a17651dede2eca3bdbc1983dbdc537428d058a6851a0b142eca3bdbc1983dbdc53707b7b8a6e851a0b142eca3bdbc199477b783307b7b8a6e851a0b142ea3416285d9477b783307b7b8a6e876f714dd0a3416285d9477b783304ef6f0660f6f714dd0a3416285d9482c50bb28ef6f0660f6f714dd0a3ee29ba14682c50bb28ef6f0660f6ede0cc1edee29ba14682c50bb28ed8a17651dede0cc1edee29ba14682537428d058a17651dede0cc1edeec1983dbdc537428d058a17651dedc2eca3bdbc1983dbdc537428d058ae851a0b142eca3bdbc1983dbdc53307b7b8a6e851a0b142eca3bdbc1d9477b783307b7b8a6e851a0b1428a3416285d9477b783307b7b8a6e8f6f714dd0a3416285d9477b783308ef6f0660f6f714dd0a3416285d9682c50bb28ef6f0660f6f714dd0a5ee29ba14682c50bb28ef6f0660f5ede0cc1edee29ba14682c50bb28e58a17651dede0cc1edee29ba1468)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1121) 1560 4046 97104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1921Form20

namespace FusedCofactor1921Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9423659621 (-671) 1800 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 9423659621 4046 97104 (-671) 1800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-671) 1800 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,8,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44),
      (61,14,7,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x33188200603a1418000c040040439651a209068222402a00c80c6130091066514000871100b0002819c1078a4418220510183600a0100064844a802280242001764284523c08a820148250018ba0a001c1501280304309000b418c02c90c00010a304a4056440001409c009c43a0202082822584946cc00c40000824fc002c813024510c40958960e02a1811004208440720c821620013142280885c2120248000812200333848c560340b0c94014011480124920580c8a4430c90c38000a6110810e000d111228d0421440231400271928e800282a3920020b2c0c300ac282800040930112442860241060c000c604813a34028a0400ce0900185340041580a301804820020090287054c244c420054207104a50a5300052003620112608143028434620200501a01282d1d104002ba960800941451a44018b00821818042248240a2480845c800045d28030715041302a0800012b0d11084142706223800030002088214290c942a8003784484100208010681e01229c00006a8a0100102632100886400676407a00112434030440110a404660c009760411800a82008d40c0605824098420a2e604000101340366410a0800089820244820a5143209b981d0014000205a010306605580903510920420861240d46a0a1018950040000a25280500c086281040221630a5a142011299223b260000040c2c0045889040249801033d011cc004418a0221a20bc02000400a40d811601286400a042240da9414a3098000405b488220359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x12812ad41a88501080a32460098444d13004131c28200d051883004c0d0c389482804144019111006cba0c2210298509d0a46006800480080204606828692098700271005805c950405489081362c0801a2823e30129030205220240126128400211220c4b40110a6151014c0a142400003208c81a400a2042200e20acc28000912271231084804148b50008ac348330229440020060153100928a133840610002cc7c20103a20188001c624c0068556050120c42020a00362805b0486200c10000304a2a710010104106011018484225a10cd9080c84d0042b0041a812801105000468310243b5531028d01000c184048034610002a46042ca604200102c0361684d2520ec0820280c16d0a00008008c2100bc890400030233842ccc101880c02400a844440050700040e411098280804484d300810918783a008410e40c4012642029256003341008006f2521550a420082104666200028809000a21589c8e105880510146013008490804230400529a0620040e98085450280050d149458010401406800861a64074280ae0440404844c15810a000180dd0000040034112485a201c03868b0842411041a00221f5031024ad0401851a22010866630082903b0000084180a21038091020802a6202242080028b40445119105012804e0592405501a2012a80001001042220d1a140903a2006008240ec00cd8d0463c00128e008a2200004048f0020652303053041324007c5094261c0082401140025451206c0200800062c00341e0023c404001d0424382b00802282d0002c11140088c02c452090001626008580810c16000819806881018002a1900958020a08408a1a049801420482cc2804020109060800000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0x1a2a2202002e0e40f14532b112b09002b80881b3810820893c49c1024c1411362e04131600ea0d0a18c43c64d900071c3f80860b8018010e043734c0b1cd098832e14084482c0cb45010131980df0040701261d13a81e4839a0d0141c641821c2a48cc9628a0562f40155f0001093005ad2b9471c2400c03780ac29c561e4340036a708d84ac5012689433d006c22980c8410c448193563d8482846c00049405ad000965f526b1d06530880001a2056e0e3513880558c112bcc480844c1b84b42760d242878218a56214185398138a034b0009988aec5011544802013014564c0c8d85840c94a80ac531c41117810005a749b0052213a2809cf50aa1916891042468986316807152e88236d198540921e7020ca20c12b6954e490924621e15468200d148011b42dc88545312a0c16aca4182052614c4f132d0011501465241b362880000430ce08aedba8839861000008a366c1253140544005a6479194325020c129ab4182a46515089da16c4009458020b1543c231248493954b6a41822982073c248150cc5b6208ba54700b4630c8b1210448b44c2a8579c80a2e4225006c972d00040f44411c651a80a949810d0d898193514064020091544051ba88cc800696028e40ce50c1423528c20f0a12583721690ec191080919ea4418d5008e456383b5022c00008865305c6b257d348005ad01490001b10a090de3564c09118410980ca21b005e6148b24051a90d8872b6001613c351ca1a80f60180121c714ea5ad0064840007d54017a35028a3499892a1c20c131c140582ce093c0ae45c3240701007d80cc64040516981a09108143a608c859c68196761038400c00e83080fe1c70004d931e118c28582b803464103a364414192041c91e48820840e6c0880ea00486a446a6514781383a0020222a2c000000000000000000),
      (79,28,6,3,0x130b409e755186fd2f37,0x1022d4ca18510000c002180840451107844014212b0204265400a20b010c14aa04818001099030181c2200043204403249484452206003284149138008700056001c01e8e840110c464a090428140a0119c00104205322012a201580c04028208308d205508404200374a401102923019048c209482a0000920b139207004c0010000e81500aa203b34081124483251001001a7422081090270109c106600012c2210c381106a900a0109c3d202000182320010a1b06002480204ae062003116002d02038820618610104900015046280139b886218001084800aa8013c8124810001302c4304258821432210412000c948c081006420b2000ac104086d0105418050a60814c010b0d200a222020056e28399002044405206800129289724010104901040a70e9903211080b109002cc04212048060a900c10a0e150040280820012d89109972a00184d00e26218050219880084208800216e5c600010041f007538600100600c35c5804824a0802092044034508362a000108a2a428800e0c0722162c80020503a1340201c414034c08408b800448940140148980090a12609004083b803038186220a0010541c56048340400201053000f08807885024c644080010550c28104250000d15284d04138065098078212049148400cc41210f04148080221240080005a4912407283e06848004001612101440a288044d0098810a040d2080c90cc206844c0001180669428c2011072408c2068111405102884062406a0a4800013145ca8212811c940080006b81092209324209ec208002dc6832151002002230801220b803a61a08102880278462544205044480401032868004d0300c304008188062300dc2c942810c022142a44c98001c62000440188808191189228a46080c024a08a80a460000688208563402e460a0201e010598002469940041503a11d0001216140400200ca3a0ca8008a150a682010210e2694000a8883a00a100154c401a485042802003981a0001c20025827117010b03640435007080412280c8061068a123200050c5010120144689c30242001006a442c441a86426cf4bf618aae7902d0c8),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x600c03e6404d80154008109440a23344220832802406c430410260120989242439ec8c40880192000409223154c0b025040000985084a07c620e000420e02059a72a00809a200041801e28034a10588018c280620008c86c40e440b010b1089203a04220a20a98001c1182c44489c30014025a846200930134825020034d8112118010c0308492039200282c0a00827413033100810c8090050e1cca81481008811184711508488820d0412860306261249610342060403be000010581547400388048c220818090c10c8500031c2a90e000041301218149d8c1c14013890302803070a0604440000281d22305dc08201056c88982229801081055c024217210041445102402035588009e42015015802c1a24200007242e898008481c71401163081ac847083e400005110800f9070002a228548c000127311148024aa09040018022040ef1914a0b0100812242126002151130092a2c984090150a6008a0814484241451b089080840a40c130aa14c4004a80c820442a2a20028181832a051200400196080168875a14009842f412800118815291042124a892a414010c003c1a2b0822000a05c210c18000f333418104402449c8902b429040005220400400859b4648010c413800819529193000590a902894424a8e05406040030500040114aa9a85106104218312501440e10c01981201a091e0068040e04982424060062045802e42340842620212a0611a024648221901e0110f50288200696a10a8422010161c002a4c669306c00102000903c60066a0800c10548804102006269390010294aa0258300c12900079431400a3840a0822c281a082221410c00224850922c65102008037205902238822c1810123440052902b5808080042ac04482913560121000e5c880490c84090943258124002478300d02049470043c8402020ac05201342c01056c000871092100cc13c0a00440d5a20000506b8087402380006584a0024441504d0db0804008d0508821c0b007c021405a9558024410040b9003221885801019004450cde4801411110340624904003e022209200d08831324021014041c75a54010c08290c66098d38002001402092090a1c01834500a185cb28389421000084105194140c86c0090190c0303200ca6310082020b82180090505762201400a2d221a4a0ab01001002d00b15978c57f4ec8d015ce164)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-671) 1800 4046 97104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1921Form25

namespace FusedCofactor1921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9423659621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1921^2) : False := by
  apply PowerfulCofactorCharts.exclude 1921 9423659621 44 [(-1121,1560),(-671,1800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor1921Form20.verified
  · exact FusedCofactor1921Form25.verified
end FusedCofactor1921

namespace FusedCofactor1993Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9195308451 (-1705) 1032 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 9195308451 3996 95904 (-1705) 1032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1705) 1032 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,8,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,8,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,7,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1705) 1032 3996 95904 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor1993Form12

namespace FusedCofactor1993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9195308451) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1993^2) : False := by
  apply PowerfulCofactorCharts.exclude 1993 9195308451 45 [(-1705,1032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor1993Form12.verified
end FusedCofactor1993

namespace FusedCofactor2017Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 9122220568 (-1855) 792 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 9122220568 3980 95520 (-1855) 792 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1855) 792 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,8,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,7,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,7,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x2d6018409004103b88240a80882a38908271048500800021419c301180102012018401864a928930638200a5a808614c2820400159039302410a6a34e018002a01080230b83b0b20218ccd901a35002905000d00da8005840443a2c20258d18698533100a52640d00048891203108480a2440089008d41822042444c000ea0102c286b1148c814000804417872800c2300200280aa20130204148050502068442a00166021288a44dc1901c45a830160aa100042c20702190200b2000132123290904064808410018960408081488484243800082130200c90f80078da81034b49320d8450001ada15a21a8640b462c5e21810609162b0103b0a8d1600a314000088000130d8435100024520890514363c4008e34656110bc5e00d440968c03c088b40453ac80a008520005c99401ce03a1205110d09cb0dc021071901d6071421981920341102500c008c428a00b0911401007209c1040c41ac50e0620000288199820a41a000420180e6603cd482102d0500b1204028020a302858a605592101d0402601860122ce7284045110ec089840848545d309a259e0049412102502005134c02e51c25f0000205800000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x3429e384a4f591d588a700620a4a41093f54488c615bcd28bed06188b73534b203353d58a60f861300ab031804d634352310908881304ade002410142da028550de6ddc19906414d9c20a090025c334002d04ca0382c3b422f74c676586ec49fb0060b0fcb340a9a0d8b6f852aab13a4829ae8e3bc0e30243cd601716d0eb00a800204c584131099164e57a3853d9680865351af05c91e2a25881b8428094470f3ad92274180995871a1d9004c70021d0000443182e1b4d0760c480e7e53730510172080bb903b8e904d8a6948d54e0816c14088345230700102ca8d18281ca244acc4011440119a91229c0a0c58a9a04007062516088141b4083945894b28d904b8ee84ee808274045063653f3809183705b6c3a0c61100005c200719004dc2c7054c80c17224dae7c711480a10ec08d02a3c49d07ac5653080b4de50e2f539b44c846410d1902000a806b85b4740159e1206381ee38baca092e46aaa50fb68d82ca81669f8683006fc91bb0d3731977a216e1a0e129905a001661d200482821cd9413048c1ddb3d8550a02fa140412003da9064088848462561635900c606a806430b8328d5e56602696567688c305be8a59ed431889157e48c1292823007288d1c4d79290e3ca163713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1855) 792 3980 95520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2017Form9

namespace FusedCofactor2017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9122220568) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2017^2) : False := by
  apply PowerfulCofactorCharts.exclude 2017 9122220568 45 [(-1855,792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2017Form9.verified
end FusedCofactor2017

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table1793 : choices 224 32 [1801,1873,1889,1913,1921,1993,2017] #[11,0,3,23,5,3,7,43,3,5,0,3,0,7,3,0,0,3,13,5,3,37,11,3,5,0,3,7,0,3,19,13] := by unfold choices; decide +kernel
theorem exclude1793to2049 {b k x y : ℕ} (lo : 1793≤k) (hi : k<2049) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table1793 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor1801.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1801^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9837740425^3*1801^2).trans z)) limit
  · apply FusedCofactor1873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9583981856^3*1873^2).trans z)) limit
  · apply FusedCofactor1889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9529787044^3*1889^2).trans z)) limit
  · apply FusedCofactor1913.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1913^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9449913962^3*1913^2).trans z)) limit
  · apply FusedCofactor1921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9423659622^3*1921^2).trans z)) limit
  · apply FusedCofactor1993.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (1993^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9195308452^3*1993^2).trans z)) limit
  · apply FusedCofactor2017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤9122220569^3*2017^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor2081Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8934215990 (-1281) 1640 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 8934215990 3940 94560 (-1281) 1640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1281) 1640 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,8,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,8,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,7,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,7,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1281) 1640 3940 94560 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2081Form20

namespace FusedCofactor2081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8934215990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2081^2) : False := by
  apply PowerfulCofactorCharts.exclude 2081 8934215990 46 [(-1281,1640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2081Form20.verified
end FusedCofactor2081

namespace FusedCofactor2089Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8911391856 (-1961) 720 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 8911391856 3934 94416 (-1961) 720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1961) 720 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,8,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,7,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x44400658240002040820625a4a2cc006406094000602401000508c12808c0058042402006100e60062b099c00008a420461060020c1642608f20482400015a86000210e00cd8019444a0c2f0203045460a0404228811001a0048c1ac589e010393014948104d0202420200040732001242004400928502881800180848010804a46dc14c820010880d15000481d8040000228042040401222022c05880020540044410c6922006a38a00ba4062640111c80087008404e001024a080010411a0200886090410202080c22844009040008682a401240021530b58010082b19043382016105c4c38800c1304e441465001ea490a202f6028080a093340ce040102030004041401004c28088804a03764214298007426401d1540d96160220f401001028813dc28e05190000000a10c8a93118b950000380c210592a94804ae401320c01071700401a44240a0200c0004c814900085002a0f0d42889000008142a0e00181a00051800021c141630402cea20419000882102809084044098690cc54c005a001050022301054302b41a0942d288488608b20153a0b00d1082851850000012181096cca240a09880222b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x101028000280411020920809882e10030c0100010100608000000e08010202000204101400581180042892060706e22034428028000804a12a31400b00400200d000240140209f4202400702308424a34005400880020000449002040004010821021140000024400022801410808000210440011142000100280900803d24618022008113160052602802804001040052000010480002120005a2e8888018401020200110028081121006501314194102210410876208000000102806050021480314191e0000006058200000c0182461454880c00c268205480840c5d20800181242114421240c000825d18108095020b2180180895143120c008000020d030000083c4c146009420010300a040000000a237084104220414c1464053004244000a00440020204050c00888ba2d00004200009040000250010400100a00a0b2500346440802200c3125e00804808004000214440011042000080841400a2000112000001442042084010001020049100002000890150016292108620700120217c820100120005802001026801462a429008000a00a1160223b07030248a1000c409001404102000202040083800000083004040004018600c3a08c8082482040100a0000a040403713e6940a59f23a),
      (67,7,6,3,0x359c281ba27ebc653,0x133461614802004424824a0b42280320024880a24003a3009085001b08930508291261000a1a010102cb0d1008c3004065099880130a50869020848034048098090034d19cc00822a1004384233419203d811000814288201c0160c8218014e41e0004601008c141004047190a2ca305b0600201480c0a306c141410449185c92020c240820d3a843ca0000801a836141484a20a06800200e170089c904600900110a0e30028a2c1280b1009cc261400640c23210a38000d48322c1404014a818d029301c82102a8463040003214e0806c3d2933290220000c58856884c818900002808c3000c4a4084b00484000b53007482a60121850024321902484410049b001980410440800a217016282800ccb54010844548800ab3204109440422c0084184171807104071401b360118312096520160462015504206a2a0000a485001c73001484414500065cc05d0091016088120b12a160402001181e000628cc08520105e130000050a044c02301a0005074800c2840e601102a115a031000a080c50004105203141e2e814c03b88008000209c40ac020014350d8940402bc142c4850006822c100031c000a484a20120851206440310c40941208a0481100a1a9868001151a1e094260a0103141101b0a90b8041108a6d82cc002001205020632c402008008cc1242489458022013910208c2d83002590a08030c044280cac10005890a8051c14d0c81144086c10408c05080250151a21205a1902530050194141e0a1a33240100302000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1961) 720 3934 94416 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2089Form8

namespace FusedCofactor2089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8911391856) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2089^2) : False := by
  apply PowerfulCofactorCharts.exclude 2089 8911391856 46 [(-1961,720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2089Form8.verified
end FusedCofactor2089

namespace FusedCofactor2113Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8843784873 (-65) 2112 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 8843784873 3920 94080 (-65) 2112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-65) 2112 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,7,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1001042005aa85dc0030180468205430860800114b0dd120084246a607269a104411a4411940902000039434111454193800c2832040004e8602111190826000d8c90c9481040101448430842400026020a03300c03242631680800146804407001044c047888000231208c01d84474081463e0420c621807012507a08a4041020341000cd0932954100b08a10104f141a60034a019918469c10426a7081410282914e282c001003002200802216450042449808158aa0522408153b5320c800d4a52910806001be4d002129800927e060241a3e04004063105028081100014109081aa02044340002450a0083b00020204008e1043050022840032203c0a0943482912201b00fc0443288018401a0c014120810c32804010021083022411240001a412108124048070c284a38501601a008102006494302008001a00ca0118028140065209058813901101ac14a381002175c0a002284221ac000066004bb401306320b03003024da454008801a04c0482483a040a08cb030560400001a2a402a28428d224214440000448b1090c02270009408a02008600844cd00040a2e2108988a20140981080e028440000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-65) 2112 3920 94080 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2113Form32

namespace FusedCofactor2113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8843784873) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2113^2) : False := by
  apply PowerfulCofactorCharts.exclude 2113 8843784873 46 [(-65,2112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2113Form32.verified
end FusedCofactor2113

namespace FusedCofactor2129Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8799420261 (-1071) 1840 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 8799420261 3910 93840 (-1071) 1840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1071) 1840 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,8,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,8,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,7,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x929d2000022668288408080425520620301a2132c10081a21823034011428c247808340808a210710442020250360280b14a0081212825020058044a99c004409804ae01a0060c080204340d4281102000f1000520cc08415200360286001810086e2280020288243cb002c01080c944008831452c208000c087833130a6a0880a021022000b4017a2a084800801c30089dc0605518200914c880a04204c8880c1b144080c04204c504005038c8100c210842834282800ae003400c68618c5000c06882212312c125044080d1611428001c4354012c882c8024003328004c0c85458040008283241080090a06000f140000a41a000e14c00416802611200800383d4269885010120530440111c0031601059488080820482500800458002d449091144020000d8820015a5844612060043020c82c8031040a6410049001a80859014080800844008d3602990149902069228300901580108424603115420d4802820855090423c04c00a08c53a01000022602500426d002c5881ae4000002800452003c8286058844830e0022042040826221806044888020b000a5900008a4b1d0c4104082044161e200205d49de7c1846d44),
      (61,14,7,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1071) 1840 3910 93840 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2129Form23

namespace FusedCofactor2129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8799420261) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2129^2) : False := by
  apply PowerfulCofactorCharts.exclude 2129 8799420261 47 [(-1071,1840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2129Form23.verified
end FusedCofactor2129

namespace FusedCofactor2137Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8777445730 (-455) 2088 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 8777445730 3904 93696 (-455) 2088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-455) 2088 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,8,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,7,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000),
      (61,14,7,3,0x1713e6940a59f23b,0x4101420288181248006492b0020002880054801014420002218580030c212c00804041200a80c06220104120482908c0810c0080412589508008008008a284700100022020404088c02098400152004828600282424082d080280009000058030604c080380480a1240150282c00008a0a03080022880020c1969210404000084201426000214888814348000502a100040850442030a100086018022007c004480400162e000106444790000880003008441a0020144101028987008100f000105008c020202922080282220418e0411408024001000910508380900028400c44c801400140099118010a000480e085044800400120081441038c102220a008224a020201880504000780408070c8a040411402002c1108060000880004f1113040003a340010091001f002200c030800428602110508100042a050000961408889420003214021080001010424b4c1820008a2000860282880001a0a0540124280900e00819030600d000048000a0085a0812120a0030a09002540010c820188810102022000400710a288008008008548d2410080184081884a0902410402230180a802410100801a42186000d0c2200021140400950008a0002006a4930009240c08a021404100000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x1c9c6032204aa0149c10810c010884a0004c44000718812308ac202c811100528e081d2040492460012411a00048a481d4580940488410e4022820900311682005880080d753250030240e50000e2a4898c4129c60018260aa200008004e40214433040034240638c400300021000c410a81899d2ea74c0611c1002009104212d0b960803220b985101380c1608420a06082a0801298058a07a4140023905a608410400c01530081086d887051040a4220489612e020ca48259868418004ac83940326060340071a20c8516502423002e4004d22e2840210978102922300402d0440000840b005e5204821065f80844051224029208c0d060280840a48870004480488441602a814290008100810b30078544a8504100004a440c91a4093c4100c01a21a9848c8380a008815e2180500814117046f420015308000a22a30922b0b480a00188d324107888402c4a0a0540502810401342905a001032006008d04002107c38020224401110c851404800d04005000808d89509420a00c1808110194c60560280a081925bac04802400005c00c14319513c0004227140c00005228804910181e200010c00ca4621149800098810108c0c10021b8420024206e901c40821a0b20222a045830890d348e250a22024c2022010004b170824821604e48c8440002002849c620040346425954701009d101281202808301094b02a020553b0024a42080694098204818035040044d00c0ef082014b6000589d861508084c50104140810904c00000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-455) 2088 3904 93696 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2137Form29

namespace FusedCofactor2137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8777445730) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2137^2) : False := by
  apply PowerfulCofactorCharts.exclude 2137 8777445730 47 [(-455,2088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2137Form29.verified
end FusedCofactor2137

namespace FusedCofactor2153Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8733905351 (-585) 2072 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 8733905351 3894 93456 (-585) 2072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-585) 2072 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,7,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,7,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-585) 2072 3894 93456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2153Form28

namespace FusedCofactor2153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8733905351) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2153^2) : False := by
  apply PowerfulCofactorCharts.exclude 2153 8733905351 47 [(-585,2072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2153Form28.verified
end FusedCofactor2153

namespace FusedCofactor2161Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8712336811 (-1711) 1320 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 8712336811 3890 93360 (-1711) 1320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1711) 1320 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,7,3,0x1713e6940a59f23b,0x2821450008200010401189590b000000aa200008001444080c04180804102440022089000083c2444208240300108400480841818d091009c0009019080000020c3085081200064150e3000400090194c012421000803024042404248012400880024104008600001c0308050040400c0202d82000043800000f0a5800a8000244225002c4400500c4002120000014948400508142800002a84e00044c009840814050200020180e0866008048980006681005804000e0800400a04402025404193880088402081010448081200410042b00c221300020410e892290000ac0020820005d80dd0002082001a80004a248b8410200064221806a10040002408091040408a01088008e4c101120201102801000a3800100d0040b30000c8900803308300c020002050140c10c801910003908a00000a140850010949400000242009180500111a005221120000a800d285800000e1000020da020180101005008601c00003080104120008801240092101210120600801421240194c04800100063854130002008508618200000284c048001c8044858c0c1080900108400601208211121a0800048822001120410080c1018081114000800022a808000684d48c401000002080051420a3713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1711) 1320 3890 93360 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2161Form15

namespace FusedCofactor2161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8712336811) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2161^2) : False := by
  apply PowerfulCofactorCharts.exclude 2161 8712336811 47 [(-1711,1320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2161Form15.verified
end FusedCofactor2161

namespace FusedCofactor2273Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8423738515 (-2145) 752 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 8423738515 3826 91824 (-2145) 752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2145) 752 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,8,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,7,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x8024110b8801c0001183a9081324a90a091420608449815f236100c0008001081cdb10d8860c0446440ca04409841010018409381c2441124924be186491420e0151438400a2100d02050002204600c022260100cb001847a42c62812034aa72344a0102a2bb7a62a0408400240a0d015100500048001400aa20c3800048930000102220062842000d1081c8080420823a001390112be86084091221008088ff0138003488051228000064004b442108109000450041065810b20a002106010020010508228814209080305802022882042012000c000c978000082027410081d77d0289a4120d31c206a1818400900420580892528c51924012328aa88865604024a871f12820d560a09102030114800082e0108008061a5a9885a1a9880a000009490c041908643c000080400244440000b90280080006710e11da484381930001142244002022890041006008d04c40504751c5464042420150a054a22f58c950644419c202694463508f0310c044b0108d0a0289461caceb030089e0381c089420005a18084840084d0c280489d25a0201006244080032853315cc84046119200813212630500f805da809058911095a1938924835820d61240419404082072020101205a400103000640480000101a48681108052060f16030147fe0180e92c5150100e82a00094200100504000004c08185c60180c2af22040b183040aa1082842008280000c8124cdc20d2931000140324112428144010102b04000848c72847900425044580000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2145) 752 3826 91824 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2273Form8

namespace FusedCofactor2273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8423738515) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2273^2) : False := by
  apply PowerfulCofactorCharts.exclude 2273 8423738515 48 [(-2145,752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2273Form8.verified
end FusedCofactor2273

namespace FusedCofactor2281Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8404030971 (-1769) 1440 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 8404030971 3820 91680 (-1769) 1440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1769) 1440 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,8,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,7,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,7,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x14080001f48714ec065914008148101052400f348b21974542420432206e111440429ce68940c300c8041701013540ca342818a1802804091a014148108256780cce070084000b04a08333022800008c0e046b04604107209e010051121a00a284620060148110500930330851c0d70131c1080761a72161114090b80e74053274000942002026b94405a22078062d2045600f47a110d4c58e200478d851412209448801158436190000220000518a00d142a1b8101a8d120c10308f468c5a04c2b08b50b6b0001443609925a58102b63c003e1260085908200038484242250202040d23001042024c04121298909900009a00813081c0868400102a0d0182b44701307644a229080cd200a8442c081414025040819008aa028008018860029c3d0440200050260511ac2868100ae40064448408830562012200448a02421180912224001404c94a01199432c3163480868b8448434002b601600041280158b01366630809a1b83a18842100a800300e582ca1048193813510040828650c20294a00838c192292e4c300430090081003101873050800020142411c821218a82202a04823bc10401204300d68000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x805a88821ca8403082310000ba01111600821e7c020104408884829044c004a705804010a041100aca804085804c232aa12200883040858410960c164406100213205802040a9824b2a0200495824c601801c103a0c0448a0130a0000a8c821888887001080a43020088d920102430232be00c001280c0f908420a302050a4f00a230018024112210414f3808120081610c1040f2082112ec04420e50104015028206281e0202060c2c9620054016024c0808485800aa320c380c88840014b24246828a50006403c0405b24144236005001008588045908e230580048044aa11188014028840641a0270012102014764b810b12609001202204a1081481087b80060020a403b0020010d9210830018040e92b8200004c182309e80c024c0001f410442918538202400c094a448409057c0894080640494020322910421261404003c0104aa9808c40003a218458b0400960b2c480840106048032004a00a3a500402e1484c48080a040431381008409441018803c20454883b0c0a108400810223412e00511a4100a08806a2041094100c90c44089828c208058474a440020c412802500838305900142030a20128c20041094a3081600604a200c2b4405101085a060418200d988c2818028af04444490018802888c689800030200724b004210018924c02102b0cc204100686010fa88840831048409552570060040800410924413042a1c80a202021214048ac88fa904401010a18202c0406459882a4082003c00a4d50401404a63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1769) 1440 3820 91680 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2281Form16

namespace FusedCofactor2281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8404030971) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2281^2) : False := by
  apply PowerfulCofactorCharts.exclude 2281 8404030971 48 [(-1769,1440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2281Form16.verified
end FusedCofactor2281

namespace FusedCofactor2297Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8364959404 (-1575) 1672 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 8364959404 3812 91488 (-1575) 1672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1575) 1672 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,8,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,7,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,7,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x801300ea428223104321000c11482a28012610702b4049c20402004af8028a11e8300a10101c0045008912a0c46a1000c24d0420382046900007120c02e282c100258d18081020402a294116408002c8210702832d6488000241119021008256821400844a200589ae30060c80140a520322b31004003a100114a82910a0421e420821001e050a619034808000c521888909604500d04483380070c08849000a417a60105520481080502002d312c084038120208900cdc209a2042b024807044043400061386c306490007105035002214054c7840902418032860022a600001908c20658040023b100a80a230d0181003048530095201024220c414004c0835a220848cd12082c22040810d389001104208422d990040089088c0007011c10015a1202158202a64854402016880a2021080210705c703a0040054021a09a108002104868020122c6581290848e0b46084204011898202095801e0c04511c80480824552108c4046800248c830400b08800ba88c215041802c1009e00a03020526988002e4062e02044400810168801826160128113850004014068327c08094188020ca40402800d20449800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x4101420288181248006492b0020002880054801014420002218580030c212c00804041200a80c06220104120482908c0810c0080412589508008008008a284700100022020404088c02098400152004828600282424082d080280009000058030604c080380480a1240150282c00008a0a03080022880020c1969210404000084201426000214888814348000502a100040850442030a100086018022007c004480400162e000106444790000880003008441a0020144101028987008100f000105008c020202922080282220418e0411408024001000910508380900028400c44c801400140099118010a000480e085044800400120081441038c102220a008224a020201880504000780408070c8a040411402002c1108060000880004f1113040003a340010091001f002200c030800428602110508100042a050000961408889420003214021080001010424b4c1820008a2000860282880001a0a0540124280900e00819030600d000048000a0085a0812120a0030a09002540010c820188810102022000400710a288008008008548d2410080184081884a0902410402230180a802410100801a42186000d0c2200021140400950008a0002006a4930009240c08a021404100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1575) 1672 3812 91488 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2297Form19

namespace FusedCofactor2297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8364959404) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2297^2) : False := by
  apply PowerfulCofactorCharts.exclude 2297 8364959404 48 [(-1575,1672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2297Form19.verified
end FusedCofactor2297

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table2049 : choices 256 32 [2081,2089,2113,2129,2137,2153,2161,2273,2281,2297] #[3,11,5,3,0,0,3,5,0,3,0,0,3,0,0,3,7,5,3,31,47,3,5,7,3,13,37,3,0,0,3,0] := by unfold choices; decide +kernel
theorem exclude2049to2305 {b k x y : ℕ} (lo : 2049≤k) (hi : k<2305) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table2049 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor2081.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2081^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8934215991^3*2081^2).trans z)) limit
  · apply FusedCofactor2089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8911391857^3*2089^2).trans z)) limit
  · apply FusedCofactor2113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8843784874^3*2113^2).trans z)) limit
  · apply FusedCofactor2129.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2129^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8799420262^3*2129^2).trans z)) limit
  · apply FusedCofactor2137.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2137^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8777445731^3*2137^2).trans z)) limit
  · apply FusedCofactor2153.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2153^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8733905352^3*2153^2).trans z)) limit
  · apply FusedCofactor2161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8712336812^3*2161^2).trans z)) limit
  · apply FusedCofactor2273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8423738516^3*2273^2).trans z)) limit
  · apply FusedCofactor2281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8404030972^3*2281^2).trans z)) limit
  · apply FusedCofactor2297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8364959405^3*2297^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor2329Form5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8288160935 (-2279) 480 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 8288160935 3794 91056 (-2279) 480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2279) 480 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,8,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,7,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,7,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2279) 480 3794 91056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2329Form5

namespace FusedCofactor2329Form27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8288160935 (-871) 2160 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 8288160935 3794 91056 (-871) 2160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-871) 2160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,8,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,7,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,7,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x3a1c18000311001aa094082520902ad0960840124000a0013189004411009422528020a402320838840422388000080c992a908813c1a505004a020a3510202010488813e0248822a01c0501c00a1829c5a18910100c0140943720038020901c44543011803298e020a87150008001a5088020882408c500e0840062011c90b10a02268008418400628064904a02092090d0081020821a0500980800760020801391440101ce090c151b0403188b26080224005c0a011016041480008f2a200080060c0190c50802420c60040248c15004c40040227022060a3109348480a1c8391010b03120068e18019193e00020c1594011e00809715803484980032104078044a08001e102011a0202b58801b0089414582100f20a22b04008dd4900849acb0240001841b2c0830131404c00048424428c1dc009104d82154122051242c8a2345020348024888820a0802ed0100006003204ad480c024142518120a055000380411248c019040081a8c3140200513c252143020000645a10200110513ab00400530c2114403a5238500020d08c00318408664d16a0164a90221012000520352845402122413c1060301800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x9010306c841012e00880400000390022050904854209a90410c821020ae3820b0912124aa420080024a0420000040099000000200082220028040004010a028080c458a2a900100000008908000018000064008a1400870923024a42006ca90700e01402d030509002d45282a83030b0302802438a22c01222c0600460000088000080610000080018584205516aa80002038438010e14d00400200002012018163d80002258c1010480200000440200018408108080006060a050306481a8804002000420101104e088204a8aa2c00800000004024010809002500000201800804001800000c00100800c02000005200480840120100000000801a2a8a90208839044040210002001008ac0930605028303000080840810c0002011000002009040418d220000de340c02402000020010059438400e10e020000aab4550210d0c000800004300800008800003100301a22401a228e1200a060686060aa0a515a004850605a0140380704a9b00212920624870801428801300000c0000084880000004004aa28d118080a028401000100a00222080020000004c8010000021029200080212a92424486820e3a820420984104ac8215090485022004e000001008803a404109b0604048000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x11b0015b00042e8002043044880860007c810c0566380004243320291819c088040400223080e060a122c500450155444168010c8c9080c02444411008040902e6338021909020900126d20843e01868020380c012244000235d80025446080928821980230208ca20830064845c01a81300060138142a5210840b125000805d401a8004001e88431ce00420c02140e2ac1008051100a0820d3449144120018464880200e4102036488830028c102648824301040e18380460a120100a940b04a8404b4b60204008490c0820b48042406908194211820118211c22840080424125a91807c00a11029400521a410114934024220aa081224004222a88408810034646254122012e244400d408202205c1503c018061308e404420020341ccfa0001117100004a2023128120409429004012249306cc0124101c0040870b102a141a824450a00150200108843319908440240c61e04006801c6c09212980053000c490400a4a0581091c0104504054614602208000010b2e2690c080589180581110a84528500a8554810083240100851820c4b8408628b0c2105000220803493000a28590400b8280e0a89017a80284f0008210020060306160c14038509024210d050143411008b3012020332281930022284489120880c2148c04a000acc00101ec01580482f00070104c08043e0182021c145081410c852591200140100ac462190e02100243206ae1010014a1080518000000032bf1a180145118a88034501180914082e0200a48ca63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-871) 2160 3794 91056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2329Form27

namespace FusedCofactor2329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8288160935) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2329^2) : False := by
  apply PowerfulCofactorCharts.exclude 2329 8288160935 49 [(-2279,480),(-871,2160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor2329Form5.verified
  · exact FusedCofactor2329Form27.verified
end FusedCofactor2329

namespace FusedCofactor2377Form21
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8176203896 (-1495) 1848 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 8176203896 3768 90432 (-1495) 1848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1495) 1848 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,8,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,7,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x196000020e8263061200401840b00364b910241c881428805922005760501122481981200068a88010b62800409258c29101014420828814158e1012216244a80202b2040a210e43700900800810c8122a1e8420058040e00a580e618210049c8028634829612405251400c00d81824601005841a8419003192812700086858289a08e00040042bac0044060102484507400b81e201008cb0011904412834051005160400252a92e04420083800c4d0a220001050295b00e1a810028a220c8406304a541204c00806884228242901000fc00641505281432408020d989320801011328602218162618082107290088214616009cc000b06802c900c4002011580bb010b600c0c8520b02a10292080034454e401204419009b04490241845060440051a84d0040a00748444098b018501402a0925009b60802260514401a08088f01240a7000526a24208c069400204c11002904102712670188020833111310c1586380a0188400500008262503f8c40205e0a9000a718800420292142555400118806148ba00c8808230002a12842d8800ed40120c0442a38020210341012129414a838c8510840418883058630150480900b244a84a260123100850a0600200930672861042030880284e24c318000aa170640007880200041808d85c02c702001031039a800d3591820204062704008910498428444a6150090c80321061ce850402301090038870a28100028c1101949006c509908004a00280a08518f803283040092c10908180000000000000000),
      (71,37,6,3,0x1164729716b1d977f,0x4704081081d040020810bd80180040030060050849100042920a80010845514280014a0e024002066900004a000019026092412320485101a2580501103b88022100401099330102880c430002820e025e20841000000c22108068820852217e209020820801c3028614038601420594200555704019810081c406b3824c00002c0741828040408024a4838280100838882b094431009d0004426002503a0505160400408020a430441154040068120300944204461d010024a3c8c20214caea0600609102e0341008173a09a8068042240a40880020a42005080812a030a5c8160001188c889b0a000ea002920002452010a809414a2382a01c24040028210740a8041ad800a0022004410500286e4420b445182012a042200410c40461259206aa04284420c80d42c0c00465a8c980b00420e519221102088012b2041c80002200193830940840310116003208029008200d200078d10c31451a21019310029000208692147480800c1e059010840012183603f9200610980a002390026a72040a04011a506100084c436208002481012004de82a7102181c4021725086407414c40221c4020300405303c19011002004008240064108622001380006704c09300aa06b04491f06029342020aa8c04c25090420b504502648200005446084240682400300cd25b990488230246e00262410a3058102440014002215204900a980020811424101a0730a39462001003465140080050890f1c0b2850027a09081300228c481c9064042938882042cd034204000904c428188040314d81624434140a3236010c13610c084066a41a4a214008b804285040085b18a6605c33402c8a24818042506b4880e5820210800000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0x3dc180480003004031015456805008041280c08964134000122401400064440c459220047031a084024800180404001010c7060841448840180000c80290a5100808a087060404081e460322a030104804414821405100b00408015202800020a2600910040a00204800c81c2560c0000608948c01402824000270802208809108000d8112885002000a10081019003005ea200688850812000214840580096101190801b00002610848311902443281004c00244040820844000ca17040040463020b1000208081000511021e43042044040400392000a9020c9a2824b0560008232001209c202800008d0012055084801210910a00f0010602002021056080181460042016050100c2302008801452004140800001810ac80620a0910042801008ea236100801080c61401002100820510101204c842100d2c080a00209450840084f080201045ad1040200879080108514820028081a580421899024040450208042004014318084008043422b880400a1004482923009a840c000008141002514008802062180405034021003140c00835042020020304006802844842400908550a4005880000a021c8200026208003506920a2c98204a80024e001010110210613c2044500840808200046820631010010742980011082081011200190040a610204c46090843200006c0084c40434800d010d4200024085088b0020bd006004c0408042810200508a440d800084480882200872000120a014018948830000181521c0980090200281104480322820000a025400810068045014209011009040602a260313c0810103070828808145284a00980000c0100914108307184040014100c0009201082c605100224d1181113000140122400016413488180a410080500b5154046010060000900c1de3eb22c742790b8d135e)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1495) 1848 3768 90432 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2377Form21

namespace FusedCofactor2377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8176203896) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2377^2) : False := by
  apply PowerfulCofactorCharts.exclude 2377 8176203896 49 [(-1495,1848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2377Form21.verified
end FusedCofactor2377

namespace FusedCofactor2393Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8139718180 (-345) 2368 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 8139718180 3760 90240 (-345) 2368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-345) 2368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,8,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,8,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,7,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,7,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,7,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-345) 2368 3760 90240 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2393Form32

namespace FusedCofactor2393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8139718180) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2393^2) : False := by
  apply PowerfulCofactorCharts.exclude 2393 8139718180 49 [(-345,2368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2393Form32.verified
end FusedCofactor2393

namespace FusedCofactor2417Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8085745495 (-2385) 392 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 8085745495 3748 89952 (-2385) 392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2385) 392 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,8,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,7,3,0x22b62183e7b92bb,0xc7068001a0a3409880c8a048861161002c204b410940202891e60711012a1006186500542038131620042070021635388684000012a9508610869780054000a051c8c20b0091d2001c68c8848b4202100112c08d2442c200802b04204585130104d3500238640142c20891143402c482449208004cd008620640471828c81082f20401340d13003080289b050010561ac24108168a081c9011480335008d04029305668240102041c2100c2088111a2acd800e07a06000302217300032c51038692104004901cc4c820488184c04c040268166031202240108800fb9801134b14b8090008084a0804e2928468302344e2020420910384221b2801140c029c4303081031b180e260020404300c041c067808084d8686110a06a001440862b42c0994440522680082b1320008855106ca1812050245019b04c4610a00805f0500a1580108011142518a4080a80680a285a405c07b0149020540084260140a140981d102720001224e418802e414d08604250124246a004a0a09a02400a4076902609460022982510244324c07410264241e008487040880a218e080d440022c588158b4000250d45548202045d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x9a06095c81b840a01028084200c804a02103000410801680a861001907c2c4c8910140800011480023e184640a705434c00a47004040c800a008403802468141080201f0e0820088d0193212425d104134701446818b01000010090402500000831206844c0105d0008100a400ce2b08c456e040001488099e41c0844324138842d42004a8cca0448660c5b209840001d0304204240415201e00baa3914040000416104222230090c60006488a61b60888da001881c963120d20280a6596a4048235040c1800df8610905a28a00a58948192832d00d40886a28081007908180808029040111082000068c54600027520a8499a0002221a21828004300340031d020008000c0481138c0800400250f0841838a24681120840b00002864396c09886054108125933502847350200187d0706008406b10044a809203401100010140403444ade360098858074a40124d400031d90012000940100c4214c1000904602008a00093068001981020020910421020120814425000450100421009012c284120321153a423861000022470014304028082860a4007681d5898030480a0010814004581040802542200192ca80a0041000160090001880015091b94106980203864109d044029278122708a5140d514cc101810aa8080004009320002082101222091c057021858282038852003814ed008ba842818890008a2140018002200488b1b49789084018860004c2810c1202c2100b3982a41519840250a8e504a3050846002080801359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0xc30c504c8581130d82058a500d0938038f080066052b5002f0dc8842093e04413a02ad80335229402a6831822c88000163e8039ac0150243010012a201248481086a241077628002228965048f8cd814002270f310684e1108be00814300110008e06fa604002a0a229041100422160003514000111822612050083721618082b4094c510124810c00b8aca1664010921234104d002008008242ea46869b411b1d27206811482220390800a240c3f00d580688304380000844282c04554808040013024804120030845080c540236556616023080178b1641818d0121109a0101000298848c00192ca40b88984a830a00820109814024068001439e2328c0a172378c0134896808c08400848225600062800c23a432682300da0a0900600e2924c8000800008108698401060510200120074051150a02480a204a24b28c54c8141c0728028c7033a14581d924170602140044007411c2441004056902ea80006c8cb0bc204000818064140000144040250818076512270880c640186b4024500810111192c00c951809515cc21600069060081881240028480412022209010b021b108a04071691311426c3aa39052210481001b568c501961081c08944058202038080204364a02108212800040410003001038d70202161a458663002c50004090000a0e58a42e40088400608010a601528902734300a849a822029102741de86020115203182400111059f605020290530484a009118841a3001000000401a422404113c00200ccb1021000b0806854438a70436402500449000017050815308283400005424410042b040320029410100080040810a401cc1c1c05060008484019108040880818c80221501164729716b1d977e),
      (73,35,6,3,0x1eb22c742790b8d135f,0x3dc180480003004031015456805008041280c08964134000122401400064440c459220047031a084024800180404001010c7060841448840180000c80290a5100808a087060404081e460322a030104804414821405100b00408015202800020a2600910040a00204800c81c2560c0000608948c01402824000270802208809108000d8112885002000a10081019003005ea200688850812000214840580096101190801b00002610848311902443281004c00244040820844000ca17040040463020b1000208081000511021e43042044040400392000a9020c9a2824b0560008232001209c202800008d0012055084801210910a00f0010602002021056080181460042016050100c2302008801452004140800001810ac80620a0910042801008ea236100801080c61401002100820510101204c842100d2c080a00209450840084f080201045ad1040200879080108514820028081a580421899024040450208042004014318084008043422b880400a1004482923009a840c000008141002514008802062180405034021003140c00835042020020304006802844842400908550a4005880000a021c8200026208003506920a2c98204a80024e001010110210613c2044500840808200046820631010010742980011082081011200190040a610204c46090843200006c0084c40434800d010d4200024085088b0020bd006004c0408042810200508a440d800084480882200872000120a014018948830000181521c0980090200281104480322820000a025400810068045014209011009040602a260313c0810103070828808145284a00980000c0100914108307184040014100c0009201082c605100224d1181113000140122400016413488180a410080500b5154046010060000900c1de3eb22c742790b8d135e),
      (79,28,6,3,0x130b409e755186fd2f37,0x880254d00202070800024042000e913051000000408c98411105e9a0958492801884800000544114082008828c24200810009008ea70e3403089a1425dc01c2281008461e2104104400009c84810c01810920c14210801002138024806000060408441000a20000047a092060a02c90002c07464b700c2083088860088018040b004915170080b50ae06428065c84d504079a0400120b821083010802800930803091850296c7c00034081204104805003108002800173440801084105400a041840201c08021282000088d82200a001080aa2442482000a0048400080102719100804440a8c5a49228a800479500c88020041e10004000420600500e04048142150802c610164870e1625200032c981332b150a001297ce01906845008c988448001eb1f24018512000922e080301022004028104806540062100404213c078d108940d1808498502608a2d0ae9014464a0002813c438c68340800d3000488104029091d100119a0c2024c31682c8080024400080211d4601c111408822cf4614a10811120000ec0030000aa000ec8882495390702429a44206000022004128258084d8f8601029820920420044442610100034001c91100000b042124a90a0808040200108184a2006c080b8bc8d08921220666050114c1ae081805020200001da01091900aa50c040000c0002008052020880043540202a100c001c2000990200864049315c0291a326019b08600a847a148b02409721014000420110021186828222858cd063404c06186992a0005a4a18800b24491dd0542029610800a5b10a195800ba63c0ea92184000a009d4c6488ae40690302cc84104028000c10606540048234188eea248028046308804400b0210c0001c11081128040400c00027809024218d502895e05120940001001871180814021269c0332a249400c8420cc3220f5003505c0492bc1846a0280a24428950afd21814190a0800a420600080590502208030800024220060104d406129530102082903c1ce20f9202320cc3c465000280450402040020084b88e454a61004d010a6ac030340203782b890b10886cf4bf618aae7902d0c8),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x53c0047518cc008020220080a2af03880c042020048e1809b42120122042044490568991908200ca00140621084080442c0c8442481020690030a008328200204502340418874266884a080988c60001098c0146a2224c011a060002118282e20981225282400075ec090114201a17002100140940a9198284114820428228111090942821201023221e1464424004001030f00001d80880310302009e28124b009840801098a00010124026f05549182c140a8000340688810600010604e1c0040040993890122c02049120416c00084016c380020720539800c01021000004858a11ab3e0a240180c8440386080b005403a84a4290000201027000a0b680085004dc028b20241390a00c4c090316004820880a90c4084ea0a400020d6208e292044e8600c006128020d98140090a21080c24c028816705618012c202c1440cc0254208328903280009840053e68244002201d04001811400700644410a280194100c454000113088034c101c40d10b81046100239400850a00b840460255c0a3848c1a00d44a0140102888a02108c0a30082140820410d0488414111a2680000a5e83651082a100c0082803d028028005668041000428a344241082124101115c35080a4054c1000bd20f49002500102000280a0a10904404088c070400a002004c4809b00166020385a480087009814a800b061822322002a8a4c093c0009060c4083000290a1c4304100844255a4800201c124860180414920800d1528002028015481c082c0081044c2021a22411070110057004043484200ac890041948100a90081240109210804c84224c0180904840650040a240347050904c6203106009900215000433198808a44000040310900012e201cf51068061861900b800070006b000504024854c826480000c10c51b10c0b812241a0201c1040404a4458b1106c00820014004aa18340140685a480240044100ea1612442c46c00a20404009b4a48033a1080e0020044431822d842a015204008018c7800c0010884384f0d100020145062004108060210868102c852021108158201c062402300032501050c86d110090490300000820caa10208ab3040240194704080d20540c320098a14b998081844080054009544c424402840089a43206204810010481080d0911581000801543928220458fb1000220460005978c57f4ec8d015ce164),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0x49841220708a0a001d823d261072040041a9a00742b8913b410108108008c4000201a720e205410a8c0222a42c51e000e0030e00a10cc4b0604151642848004010024512401885042140000802c08073256900170302264c0306420840896a19c884a105942e40552200803d280823a024440460c514ac34093248250004084440c504031800010800e0a20202149e080640c9040000503004422c0200100205400252a22320409a8007c143064f18680003a83611250800e41a0819216205a4a920300c2210904d8a0010b01480a010022b4010640117ac822444610302a10406592112e0845c1291198089262c0688042582960904981ea40018000210018018012c488008040290a404008c4000c4d410518edaa100020042108820bf00310142281015042210438008010d84029410480c02022800040024058482c062040a1001020882620203028644080400490271008106028001a01a593a80a00f7400440142410010231244020100f140513a0945a2406104e092008c01003110003a00c40c030501280653049130c10829e840180e01000aae200200203300008040134222cc1001432368a2a02909c048008e420d0c080a40c5539412228000c261096610008050202a4024080dac50c320c0c1802801044d520050410038307000181249a503348a0525028966052c9240c0007070e00410500255910400a0041818261851ad80812012a4205008004334843218000822414e55181280818582138800901c84a02a28b6261480419a221640100800066020020023aa80040380c0109ca084186449065300a4051601811802e00044600401800248390430122d1482e4541478040201124620400410140110017780280ae4d2c12c000a03040804720490010081130a0602023208820400428102301a090d0120010000a202018090414a010d8400800e104221054040a214046007e8208842100200002adb8c504159180011880301284a0100800891a400c00c00420000c0012bc0c904034a0d21008b01a324880cc44a41d1083a4424d301042a060431112209af4401305016a200402809406840028590484221806024a92d023424c082c1380085244360ae0000b0c79306141f000ac91026222a5200150200400201a21100605000010498130083c9420202283800840000c601051811108100052082648161a94518310111202e2080a5e00802255013a14d0429089cc2b4881082130601932206074004b52670091a00800014210508c01245120040100090a1345410302919842803860038003c51a12a22018a84150238272c12000118800840840416e440ea17002cac100102704325e20dc00282887022410c924c3c46fd594a6afd88f0c8),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0xf8621a0642341852310f220615f00d8302d1802f8603014e02ed21405a9ac02362808217a044576aa01e5003c0019c6a401000220be8e00006a4080d08011716cb026400245310dbb40d408158404058210aa00081800406ac454511b1a80a770da2438e4a651c880210541368000040000a23090031553895412822d0d408b9043611a247980000424d48c7949168a3a79250240028bc040aa10009800408b446009022665004002400532cb150049080000890c000d080a284a22511360e8ec42c2e2402001e288412042004227121040350950c990586ca74680080084194110121c0a130002080000680888882b12189c44080a618e000028240185126a0c118038b14c0b646081ab4001022907802285000185b005aa08820808e212616e61ab4c1e0a2294206d0a78a651102490462230480000130b15400129c08a14658960466c160a1860a1a19c4040d000012480112480a000da8d000115012040024414114116064c02804104361822d09408a122650872f4094c0928a112b302e3909032ce61a100c604c3a42a3411a4a211d018600090200005d031240caa31ac0314c8682520d16056861a0c00ca00b6c621acc459018019010231001a18680059080009200a8102600d2c40140c4534800088c4800410418202120300222808205b020b809000121d258045004400da00404023002190500f01d8082685325039804e2c281d046980d3900368a485a002150b362c00041889c0e240f0900104106022008c0010110e00df28007000c0918c686246a877009e20651930a109a2b0a10a2329dca62284286a2c842864c53023c80770ab1230b18c4818007000a7d8038440400188022030410400487812381c88c10001a3668542002d0928b6004e580cb105c0a1a3900ce052650b2080dc0780504c200620101002d8011005100d25c24000480e8206d02080a220060242020c10410009188800096511814011a58032040a8024800084d000b0c2c004620404c00c04d119ac231b6802980182c30b5034582520b0994601ac62a98124605d000020480030c05c42292c4162a12e190318042c339a60484e3a066a4428a48194817a708532242881485a20c36104100a0193034414414112001024054400058ad8002809244009240000581011cc2c2830c28341b310348d3142881ca400154686400000906223104920445328f285b0214a2283c196ac33b432423880820882ad006d0c00050a200f04a2040016ac083136819468e00c4182b2450c0120a000038c32808111c8c246a0888880b000008200064281c2404414c10800800b1729b0d04c985485601042472210021024108a3c0020123a1a11b8b83644522290a28085800184880000849005469a650012001005332204803116881000c80042a8101e8a00120524f2e28b4494f189592100000cf122c436104e881585a20a41548e554600486228000100000b64150420089c532938e122d877280ac6c451511ab01000c08002a8420d01010d40815816ed84651200132069b4744008580812b000038be8220004012b1cc001e0053c02ab751102f42080a36201acad01425ba039406030fa00c5a060d807d430227846250c1621302c230f8000000000000000000000000),
      (101,40,6,2,0x1391b7f0d30552a832c3fb6273,0x100314c68a02e6113100082024006a10001110200ac20cba0c980006018803240a21cd9201059801588083008186510041c28a008099098821ac8110a11024f0e000e4cc02020a00000e2342560800101d44c1030081d200404012200202225e141d022852580420220578650240120a60284406c0314c2200005a08c022881520a1b09322120005a00806216608a0129000100021dd00a0e24d0005a2201010c201b81282102c241034028a4538021c00951083840008a5301052008650c4004530800132a941424700020008d00ed30c4809a03604000264592400010c08c51082c4f081290150c086080021a82190871e1011a018a400810205a042418800353302819900681404b0a1101880848040235240e060213008401004413609b44a680cc458008e769802000220a0040780321009a0000c38282751081827040882c81066100808608824141058a31400104603c0461500486364200a9d08080008314300472035001028448208434852194ac008e2010a90148000200328c10cc0a00326010c8d20300101531082030140a421960cd00e088088a60270004c08a11001053d08048078042c20229034855190162221000480061530c345800202186b088c8002010040422604870429d40a4b00203093902c301949002020003850a4112018828008541180c1d40002c802680800884705d21200a25000210045014960168e908928005245035101000081d3918668840228a0230880a401a0a0360a81885040c20c008804a401585aa240052c00140c00b251a02061904e08001180c1060a23008506114024a4522302820680842220636c20c4800806022083459001e2b82a115000002b980084480024ca4030200e2082380206012992000910800cee000005442a0ea3c004d160820030080091821b6302221080b120a06225129201443050806220304180c400083904c30202c566801814001a500122ad0d40109008801821810508c0a8360292c012808862028a20108b30c465c080004045605125000a4884b8b4034940510042000522802425d0710880080b2009a00015c180c4150800a08c024412850e00020200494c061a04e4860240692815ca1070903221010040200098886b0c202000d16186443000900042223404c5509604a2021a100f0090085e5040044688190007203288808838059814c212814060208465404006035898403260028198418a600200009404a840238801a94c2509210820910a0400560271006146080008085ca80213630900543101e031040014628d0414120883080804330409a08810720c0c45720a0e180002c8042600f01002822000200cb738800d11980b2916c836411004010806420303812562010090808c04428690140b004cc0a066560008c12102d0204080128c02c4043c7084c20ac20008308185404a408711a0845188184000124d132004103602c8091865b805880020007121414aa640008651001184308025040652880010e08454881c200e5128a01604121a0420a40ec02184040222d000592380805dc200040004a402883342300802d00024226486c2825408a201882d000022194601b0110e0328240120530f502202100d050a205c143d222020022401010025c0806041915c040008352962380000282020199380038792044284409ac208c84c808028a1c1004530c08060808d400cc04024d9c228126008c030000c982e9821a802044400042b0016020800464433a028b19460041391b7f0d30552a832c3fb6272),
      (103,88,6,2,0x16380e9115bd964257768fe397,0x5003840e0532206104800180202110a00854830005400b1050008103862222bb7010a10c107168004010988440022c09118c00220985b01241800e0d02d1d40628ac001802740942c04840ec582200015ed8a510101001201001440020238002180c1e06810104814281010002314001928262004042a416891472881ac98014b1099003044233b000e148812b424c8467800082148002e3d18a0e08400800e20a804922054080084048000800111d65140c4112622a450c40000d001000003a201b0102800ae000e254080008401820104272690a5000200850212c089100440a18221020a0200a00800b30810004a91012a08480a92203004e63821b44041893e0104042090247b1316202a1247a38041412a008d2030108627dd000002003088270125080242120498704010163f42a880a06200805088401045524230222600227400483082024008885424061208802d209c1a094a010852d080c0b88a18c088002848008088068600000221449902482086043c840444901100501002a202408b5b6408f82804202228308100016f020988046000004474085060490004c024006242806108802348840001021004350c9440408930c684504b020a3840539601a4520240c103002210120044d50a09d010200960430d6e004044082260808045872240210852400843d20730220810f80c4942a04641a68c08050800b0749692600008904324200219020a415ea28182908a1204026300861a160600272421580cb1881048b0356c874002900190210e460ab003156b42c68e450020a01008f1530a8000820884200007084202c0e25d28820a3036828011218b06aa98436235201022010a0200508112808e1000c8a01c00280888c2081302c04212020b0017a8022285030401d40086053b10060c1510202030488d0248040206557d03081004480171049354a30420c8620004d12408c3789400eb00001000007b0d110410206000500265486044016050210a04057030a1d4504a15026044c80834e0940208200200240e055c080080001d202ca00c100100900558c010801012324300030c20d200380720000504085100b0004847114716122042d56004a00104a504211f000040313008080a00011455000c084bc8402112864a323021a40030641810ce1900140a12490220001a508020b342e604564881da0c02000410420084051842c8902820880900a49803136018814a2c90048d48328042412702f01c401893a09021914520e22c809c34004c299402814412130480049200500911054422ca02c620321c25048410719b004c02c1798a2b0004098d2693459804088f00046005100818b00ac2060c14024080601e1581008090730003121e0235510612002040902ff104281d2580f000007200060900400d352430044c8030141023c41ec8708a22080246c2003e000070202412490614000200a0c04300320d0400c0430004420123217008540193544c04420b428441204a44ad1d0128b2100058a2e81c20024ca114283680a024158418242384804d68a4026415b0820660a10005b1945240953a080a046322a590a02b00401325b420302837080885011314671004d0146078c005012002440c00c021083725211907004440000a80600c0240810010544202089028111c0e2206d002de2413710440c086008826c140c914c20b820a740281c8c70014c44643401085360406800410208425483100a20810708000112860230104e800405622580a093934180298968100e01800484240d204024023850004d2326421a980c0c015640461085544e8880404244a110887a29080000000000000000000000000),
      (107,29,6,2,0x27816ea9821633397be6a897e1b,0x13731900e010004110241301d8242002100602051102a530243599301984940b401221490c80a4a01340bb815100532a0334014020028c3090b609016400830a0603001040e400022818803c104845cc4268102020a04203619256026800400078820004268612604b2c4210d8b0081201a86054283860100e0d2a08000401002813b453942980d04945181801080b6da090109c19040020e1da0d30600104580604b02802403120c93102a0c70343031e4041830142611840c0183a700ac2009836221002609148000c1f0f0008001471145958008820050104404108081c513264e0385404150080b581504900949300202214a270542320806a28452010d8089320009508221441080c950e05863200500201e8a4008900925088848018048ca0a0c002d48038c0304020c93020304059e08b05200003008646f39023400a8052040b9c20000420864080a73666ac080004932088420d04021e037080243f8431b02400062082109230855054a0826520480410c0402128a854484447218282800b084a4a2651018e0a480614102080c80000ea2821704002a0491a06384704a022442022400719542090112090fc30000c0e01140441185ea01944210280838815280ef000a2810019500c345828028305163364001b21d04050130c8480803794a34220139058800018804e2452148009c00800d18870044de000400046a8b80409833250080ec51002021527201a125004643c426b600a020034215562124004b8140d89014809091a680444a4042c84020c018126260a06e100152180680804398300040dc2540561470a95b0048a460c65408880000000d0810310081808250154a13854680548508012112704a4410c611106c04116c982026d8808808221090388410119804cc04e1086a408394c08001080d1125106440d0420402c431120111920409624a02024c10c3251066288501822861c5214810855d4a10400006095404411448a0d50081c63c0002032c004be10c1002002284081644c40401926004c910043b954012261a0a282a08c01585460a1080497504a1000100088c364b002a128210508c80014228080020e93a8a410251300c20a8030109d08c410984940ae0a210034028140d402c300118c1221303104c2240ac5890822788000412840c840992c184202754000c11151600071550868001308080414258859aa05409030089d10002203023b055428013318680008061430624080d1480a002c0220034d6220484100e22404019320350c84c9b0040c0086c100070401ae108e04d8470010405116c20862081112092003330000214343c0200241a6884909810ac010a920a1838212203b0008001803a2280150900f9410005c0410080800400a221f60375203e03470a4088a14021a08294504941205140872420804a1c44002158498e0ca540003021004b200404272801e00502900210f5214a09423880691013400040032c0780b4a069016a02904888046029649280502020440111918a96560400b4024515a256006000001a012d229518c0091102044650f18040510600802500258118b38e388114802580c01b1110150888a825103118a1880230a822022ca864419c0050d0094410504203a861600300c4844520004b00ac00894627140b40f1816460810e0681c10010b4084812028828c2040f58200a009a44802133402b32004c820916822040108a4c004a224821a00e78423201214a4011f0c09820148008070286e2420082003056a8100184604cd41045420e020088408064510029040a514c812c01c0140602441004c4000014c1271c01c8e141100801033100076d6c0019c990410a024032244225231122d1210008934c80118690258720094d860e1800013930d6d401080018a1b0a268025800292248880060214101851a00c02ba24c04000a240800a3a0007c20030d0161714354888e002202095c85815808400000000000000000000000000000),
      (109,25,6,2,0x1752639f4e85b003685cbe7192bb,0x1a0200c008102813320a403a1e23020170001d40103078080a00c08401a2a1000184248222569320302000450413a213041822221096c0410939982a02004118726000a480b482888000823049012900092d80930001ca19488186080005a20104400213040889191a6044401220060106521a8c03c2a84010340c4b2321084000204084400219c0e26c8bc010000022c5a00020000c203a430030022056041884162d0010150a2b08405002083031414108100c1200081c3c983c0050010c810574021130201009281a233000130c0201082089928060b242782010100a87168013402a0104023200004229c4421001a200a84622c0b0000a4201250500905012c80c0a802ac10000c18085124205f51e16108026030894005048224212808902a040c084452082d6005850418c2801023002042803064540d68211a004054050050200a40702a042900069c00211218820d151202c03d08101742144001238162028388025104484840010365c805050441008880590e0275a800a18141ad212626202041010380442083c014020900803900c885900600c0002a02c7124c092827a3800001080106900a9502148011010a11268008048240220219250480083db0140304300546880030009a83904854a000611401aa17820330401200c8008193180441ab0b090409020812408260c42088820a0b04107640a38400c200a03289440a4028004250800250c710020c11820dc4000c1060c40360027600500022404a58808000bc84402c090801024b0040100258425248140e400914040b8e08800842710682900284410041a5504410510140444422462228130048710690660240084b818002000e221421090e44092502e490222400244008104183084c200052101982466050242a134c085051369872800290060a2100100c406006003883930860801210080ba8220914040011020122a8225810082a0c8203080407860001528884754008004410602445480094a808008083080214012802a631c632a00a40142008608080080a9480095112030411000801571088a5400030f010086020982a08040d220aa240204400101448220ae808042400830864e08e0030030118440042283004a000a70cb645050819642a1205033120cc04250002090860c1040801120012220493a0d24811384842142238002000c0e90801203304b0470900640a223102111101404504110552c1004111a004a0b0472108008838e81014400138140925210d2004010069204008481a01109e8000808d29012200050037200360118304180011d820c4182004718520008521000a81281148a60280218010e281370010682820888211832081240820681048686ac1100c64c08009802401066020f42ac014430002950904e0ac80060008b15006106014069e080090524c20220120900800b24428404400942054a804b04008500000e2f20a48192471a02a0001003004d089804e008048201401e4821100e0404102023232425ac140c2800ad720384d0088804110505009d3604001090910452008e0a02340e2400114217404085e01a0245458208c2442001cb0004a1028070128020500501501002c420b5815130600a10200620400a18c10d0d0035a0825110818102a04880a42122090500148860320084343c57d021245080c1800041aa00a80809a40504805052402128000681a2310a8022c0042111ca210000262010402a016400b470a80404022f21268300a4c88208402018640006622c0a480402064420175040904005001e0c9e1c0800241804084141460608200501086a285404025a34108c103502200600612e020800020002d1a200000401e89b2381cc20011081020001084262691c1604010aa1e018ac2530403002040111032c4c488810642001104122d0000830c0894c29c0006480d248004a40490620800088a09680d28003270c4100202a0cce484101b48422220c106422e410510002060264b522209210c00042a2c010018028080f0604015c00074020663c2e012826640a04080180202c08ad9c60b17a4ffc97a3418e6d44),
      (113,73,6,2,0x1a75e89ae2121f33e1211d645eb97,0x1400c00a2c10988010458000088444400801c08a01101140060305818600750bd88020cf7809c100621000404808810000a54029019a000e040d3895200791107690110b450140f8aa00564e811d4501a020180141199814000904000405401102b04108c0006308010b0a24000002a110c031c2ac88000004800c20144080c0a9e61d010c4c122880dd040c8400014000474430a8c1000211021409d589111a200064504b51000c854c40104305440008001611d401040a0585058884400808012628408008400911480084b06401c05000400883216080000050140122200c0916822029d2522418a011a419949408a0821405429131410980800200028298aa388490c18283a8004910383021330750528fcc008403c241c0040e0a21820040342051a24ed68b1402800c40000020485c40601c811364310201b200254789201156284d05cc45832c8c0c051012820088d2c2740291020400046407230040040040000ca0481e88c4404800800322ad5e36010820d2606111010612200245004c20e523018042400003000f1ac0036065092426031320e220e080010e8404c90000018041160200070009048432004a04408f08010894100c70212000028002084ca21ed55888889106b380580a0120080010180a31854e1a4c9218c00703368240001a421d26709a059d02a04009021a0442004440310404142641022199002329c1414e419209614233052b3310150182490c016a0528201d8469c2402083850d2a48c0098010061494007ec420c41b815541d0182820489018004d00c0a10408002150891a302582b288a242281cc04915226010cf828800229240ac7882118a808140e0000a8200081829a0f411b805014a468025820b0822d0ea160c2010080d9cb0220092cc44520101248404260407991116f580cd4940486700341143034289628020630a480350340001023104040090f4c000b9242c00108040008000c1401204ba03040808017208000202c080800083411002410005792124143880900c540380000004005431b144e5581c58000c01a01821640421307a0071e080a0146d215c20a8001a40448020c1401001506c100041b0540040141820091012c000a821d425b14028083c7002f06421013420c02c018000d1c0d539146c6150010000000e0151804808e1412424f5000412004416080008081a02000082740080810602e90240141800080010084001a124e80019784801010462040001605600928630200a348a16061441600730901495980d7b4444cf010321010924040251119a48022069cd808040218342b85a2086820d200b12940500ec41782ca0c080020a80003814080a8c4208f1a8124a20008a0f98403225449019c0a212288a6a0d2062c48854200081042818059000c0489020a0c05c15540ec118211bf001494300400c801892a5850e0820121cb10dc020a502b40184920c05404666a506621434824c1394141ca62004cc22041321410104601110021102c20480102a05cd02c87325c212c000120b66070018c24992c3950c6280c0400080240280d00e6b04488888d55bc2299082000a00002420718041488400878811029002610904800700020344100c00000499010b8400083822382646032124853036001ac78006000012100c0625382190051200224304044430325820840363d5aa260008009011188bc0902980001001001006270131000102044a01721a5888020a4045018189a60d119d0590a35440248f1520026c020461364409c03011d09020000011800a01468b5b922c50216010020c228381001c121e0108019f8a505706642060e0449000ae0a0c184908e2a8ca0a000200080c8414644a150142082881494cc12c4028c122525ca0220b4481802224014050000008342608801000501c013069080094448010800810a32400808011088d050d028104015c4340008001150610401195098004569051300022c4448d5c81420442000418a861171000140001098105d808a241918405c33ca81808114021800900000089aa1c6018442a000001228684008630001884106a04401501000104800140ccc41400c0202c0515c40b935002a8f814051684404b70444f002548e581038002cc04a01528000408809010004230041c80f7982008de8570030c0d06030014404402881c008011110880000d104008c841a280180140000000000000000000000000000),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0x48008020860800030ac03810108601929062280042a004804094204a0000a0802a0c73c1791a106204000b051a2780144900348c064008221004440022106012c8b56007910005d50160520825980442044c00501527d00995e3034ea10014c84a0151881c587d01023210998a80291210c100080d184050021610800a4004403020454200280121508001009805918cd040cf111c8200354309a0a0001958180010250028a552582804100400084024a098ba528002992a231184155188200201000044d0058892849801868000904090460283118160e0a17231401771a402880425040900a104022a4004060409840102508b0080204000730940100810002324009661018a0101140810400892008d8024001011900420a00448a08005600888000004800c400d8a026a804142d8d9029020f2552301015040a488b0400082800124104c19e110400014028209e0022001080491000804404431193100108233060d028280bd871040a3ada086324602c1c0e54c118cc880a024428c000c000400000132700a11522e0800202086200920a00000b01a7100001166320522a0261b246458182a044312805b003a0063009a960284c805018bca81b74604805c08350e4acb0c840002500e6610800c404202320c110018004b00080098000403102010e8411045502300020241481000010a869120c845008040212900248231c74861c1040261320e508ca122000084058498002041941c0100210001010040922400011d651007208200e184000842516200041808202300210042020060048d8201402c00500264420000391c000068e06200020a2220104850095011c08c100804a2ec02e98b4a13899206d140d14188844900260875243252042064001102000070200104a124712810a0aa00c0844800000104980102302501b02ac211648220fe2010453130908480415420000c0c00080902c080b0d01811680252488dc88b613e41001420e503200023a8e00e858508142253a22c9132100c4002c5600020290092401000cc284094a52c38342004720152085c1309842450020024000800060459028640c2d20a80007200808892022a00200000270a588d616220410020189bb2084c500400268040b60e808041040044808a02081049032818818a5042922cb98915dc0da400b1062644080c1681c724101cc83300302c0940aa3a04b4200a93221b4720082d6400089405a022e9666114a2340297985050a6d5340804000495d01537383680386008115000420d91007e184902d0caa240b001200d4c3310893a343c0180c00000f0100018268004052405024006006a0030110a4901811022002a2049408080081888850302840001022e5b01c0aa4100581202f1002f08890320849201386009088000200108444214725863050030358002d9d44820134305ac41800804124a048783503f18c0342a300a2260150ab86881d06cf104450010440106040800a08840b80011c010434200406c1260000204043003cc02420081000080a98a098080100ac30424120041a04020c0170010200232101200822200540940b00020024012069101160480042a0008202b17803800002028300808009804022c00001c8000124a59480604009512198e900de5040523000734813a020000054301720202020014c05c201505c5344227011824300252ac402940d10822433b2801037a20e072892200c28a001040e000050104021404894bc100604949248014530b10205b89920942c200000940024014910110842017b4300011040a900600141080082301820c0a802008a020de1eb31c1c5824020a091851044001004400c44c20a05000c01212c40c790494f400448314085a00e04b544206112aab470004c4580c83819690608502018404609000544280b8001048402840104020102191122c00200022d028532a4540042bd22030c39809004540ad2021628b0196ea0804910410c842517a504620f70c439538504218042600505419a00d8420008806074cc2f602027c6218bd0c042250a7490c8084103a5414410107040320805030820804509114007308f00211c072a12d18090c40d03011525004481a824110cc9304700de80593435403e6886c0000400870481cad2b0500614010041a110808a48002241a0800c048100415010959080870400444000070247186004642220000170400004000812b82c005014860745243b2310361408415024411e060f3b68314240c2818b000c0000100a38000488031206219900020100800841c40001808651420764042c4b3d2224132200000e6566c20014c2608c0090230c3022d26e0a160c089e81080480018e002030122840e80404881700079449a2000ed0b821c049410b83014d218601205000ca0f2974c84220cd2e2050d22880700047220c3920244e6d2c1085c62220840d0c058c134128c45101da60002422e719e1a0a0080c8631282000022224000008842711d00c82a0087980024411d414011083188ec94519c08000d802844528408010100805085418d9505400d164028a5c094000aea01a08202c1105838028408048011022088009241002cd92852c6c4843020c7a20298225520882841a0c90e8008c8c9642b90055000a1420a700000080008d70800202860182000808200300ac201100c3891802618208014a00094c40202050002504a60ca382aa4740f00090920089a146424089043900260084000004081425034b67c4302242b0c888402e301100444d611472a81d000466e90212020914280000000000000000000000000000000),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0xc94183000ba000009822950530033108a12022890010009275c0100042c483894d1464021144240120010bd0240440438202043344908985802605324042510021050800485000a219026503085d3a000c00a0800101810289c03caa0b23480080c00008120ca224e0cc2e280505040420d00a54506067401a0020005022309028128f06450230500488540100080118035c4a408c06026805800a0012948182ca10300928440c2042004364040812ca3b5080050a11090803094201940d46404022380560400a0a08b21412488a004028304c60a0404e00082600170509491922888006234001c5014690d02c82044224061890000812840864128200c34884510c19e100140020041415a0986442012490121028b0088260e1027109a00000059a010539401021800d684881ac7000000722074030030a2a070166207040808004c0012e90081442013440033012101c1262443984080126020e6888168400008182044968422041090140124022140c20cd60a043411400220a9474400c140404a08004846b8c1b022d080607628040810000088871c8120198c0801822198a190a0211000c124102c90201485404e182000a419c9005108a008486448004861800a88140728a00d8252e810840106802b1000040a13110d4180e09006802421940ca00040884e7008170a07c0440860690c0001101214804062e8018b80b01010061698080071024200046030982a2046ce64306400a80001400003190c2810629c0221202a2428030c1518000042250483320018088b7093000e853110a28015001002b038226801208382022484b01640951001601034150e100048641c810c35506000002032618012c4585c00086208080662811039811620028b00980a02210603d0c82404114220080c51cb51000a002004034300c03007e6012c4804420028e4ac80a0800100a3210a80824284e370014244c1000821500244384a070012a307282030401200840158c490b8421308000173605c1084401060068000d14502800200e6c140b00d42252022049cc4305c2c4880006010100084189448147004050982005e0496a2054814002030000a4aaa004428000381116c172910220c45009220a381d0084000231200c6439540805009084260204600070c0083c4161348004a38c0482002a1812600810b10d80004080e206050a4a8002035108d1b4c80e8230090c44801064a4814100080025289311140b40b082c150810500410010e06001a408e041041150004e28c82410111240a907320036c1024104a600040011220a02192c6c0c02905012c23002010a90080093100008e484c01a90169980401d09022c8082284021db0805010480c8bc140043821906a6890808000a0050119822660228a021000240000dca65690802017846850018806481c890509600808048a21c40422d02b6b000438040401040854167010004044c88504034a0078120a0000382c1580300884122c8058302202b00009020900216e0005448500a08e744a9490042082c0882900040a428c1242ac0b045200508620183000357000440153802880104834c402100134065c620603041185006a1ac20084d0020104005c828500800001280188a02182330c24e91d4040422284702128201884030004544130688084802084231ae90384420090a8602225a2d0041880882e10127004908c800044cc1a0000812a20390000008a280dd410c580743200113086b1a002488104144800e004401f01b00344090b00c02115200464070d2042c00500202408140d8520a04001d08801a9420b230300a88411548200300086e07b5080d080040114406001c500a022400282060b6119041410a430c8101380bc8a021093501104c408c2400200208430100236442b800ca040144390581320604228124108801b2283840902900010242890b15600a00002e51140422046081806518a248606505c00e000d04100082800380308316202808d680003d1021041800341e0a80212194b082042b01120052300042c8980a3109213254c200080009001708ac870510003d2004440c401c0020210c40830c003207408442c1470a090146d00062e100c593e0000050040012aa27108187ca12110008100a449420020004724a92350600108f4a250400404000088a4820081240162420ba34102b0900078858c0065192011209208204008021338a24168142106601001182120107210040000600ee1a012d024221204c1822c02118b5002008da2a9013a3802010000a05440013481a45a110209181702000811c020a6006119923281004246408a940014095b000000d0c08c0820a07492209022410004c804110a714801308a40a904082cc10a1382416c048844024400089080d30908a00411b29004aa8140081c40106a020040b90c09400204030e0323804621b0a2284301b08180100060e10ca80006d8114010802268b808c29c20109006410609c2b00131736080460440400022800a0a4428002518828c50e000d2209c24001041812a200202414242904900009f2432899206a6380001b021404081101070015604862e2285a06448124020040309025400882045880031d078085801321110440842c500341221813101a80802342021085436805c124042443600630004880a880021002313529045432481401414040250178404c001008728092880088c82ec000a19024400615b2280232810008c0280910780404408a823b204902800260b1801018034000d0a0ca50359058001161220000d1005242609061013496832004a0840a056911020290300880015319c0800a201a8021042121103084022b8d03101141883644603041a214244210c40018208826184a80083028803040440600043a26e04412b3d85604004c2003100c3011100008020282845442822016225881904b48016460004a4001688d10a2043e404100105d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x8000444d212e8422e024e6500b250018011002082a0e0c8414638249951004a10115a05100c030040020098a0f00423066802602e0020920b0899180150836108400c48da424c0941860170860041040302002200f01a026406a8014080342800e0a2001020a1044600a46490bd2e4948804a01211040044019d8020038a10c12019401038586078a2503494b08e08948a0c00200680c080c11b0409049408104680520500024740102f802462932000e188d190c0805902208c240148532001052e002713100000c402102201cc50104050c0016930080408a369200300008c242500083304058610c0915c41150c1d4180d53110a1604598209420004c0005a60000f0dc50008102a009f01b004ab42242603002a0834304f6088004814099b029412c40014610441b60103d0030106c1091a280420e2802ca1a304325076a0200009092c20408904004124c0a98004084073aa0044200880140b04091700100a1011b121006c12c05211049e1800202152078121c4050c8845180004a9282405122020e000310660290844141000028480443158002030540e87a01284440108b03800c709102040604bb1424400840242206ca348200004790414008006000804010209121c0d2bd03004019a01a14812c0124c088a81801c1c8842804e2f44e240408404431800044402284104024e40250209c4641404048390045000ca659140342280262210080420454625c050003000020aa9540b6d4044822229802420913008818a020000825080124926a6501240425200140082111881021e4a3c00635cd008200740206100884040410a366442009188116ac800002c405804a2c048071c5a202620baa4300609c18036c4000c43011110292820c810a9f2310020114110071816086285340102a0014a8050b2b33a0248412c00621a004001810600c000a86a2630414081902022b0180046968610044320041005210010080103200804480b3c0860090404f680006020161040120324a001e401882a1e00043148886410ae0408610fd085008802920000446a00a2411082905a20d084810c0489086064052002a00041112c1900b0e0000c010b0090424c0200ce503032880082201184812848ca04400420002800998043a20092205446030010d806048ebb01c0380210551280ac1308484060008401a114823f29402ac1222012038051082ac0005022082224689240600001004080ba48109008d1400638ba08040800c340012802040aa1a20009200a805288222b880068000480100b0e5084718c50108008050021e448480040811222051a04410a841bc202049063400183a294020058810805a028203228026700404a11544041d090c000602300c00840c0142110000e6491080208644023a0a0b361b204c150c2003a4c0010818d404052c224e08a6028030168c15784ec0100849408c084410404c02014c09891a0209ad010980400014220058095848050a0094a1044454c0a68d4808200203021331b0444608134534c4828251020329c4a80a800020c144e7123081600010920870930a230a08800092090448202908604002108582868a033508008400810641aa082246a800100b02c8e8789000700048f0b89a06804000ab122082ac1304180108008566028b0a0d084200103084a020910482480008828622864870824840003008624739141820000a80a91ca60204520a09196516408311106c66420602002080958b2819511104294802850090d480d00221c000100c8405ac8202c48c81940201901001108188149080401b90f5418b40600a0328839221a5010158c08400192e002185419026c3668282e2011308200844933800044a140181080180620300018485c101154429010073200a26020a02d008408d002014a0e0c0016304902021ec10a841102c502225408100090913c200500800840518c710853868040090000b0008ea2208a500a802480022c2a810200a400161800810082e8e300145880484092e80810040000301248b12220822050001aa084500e024022241aa01427e209442c0108003010908641a80a45504200e01c06eb890300d840060311502248222e100cc800a000210011029890a4090c402208008a6060539802019210480684018000386804c1a44410002a00250130308489018409085822d04a0844122802b11000004a008805085f84308103a841308894610103c2a08c013c00292602401043402030000b790104803081e68091008026040080400425004100261100430b4b1000c06a20204c0814106322b0a8001803040c001002c22001a4109202e66a68500a94002a0401650a308340c7004414402004627ca8409820a4a04444061180011b600c1c8300612ae8232022d1c700901a2900d011a000009ab4418c480211336284101010880430201700200059d63001e293c20408c4420801400252501240532b2492400852080002028c0880444821200ca222091015b68154aa8200007000501d2315102100804223200a2160144532980051004e09010141311c8205201396010410a201110000c611010810123917a1900a1089c1c00c0a888192401a40942c03cc0100605ea581c2448204010080030008014104f10000209629b0221201080112142e9030102044871800e0688401110a402f2b8150602000d46110090a000041411084a033046000382022450120a4a90000c5108185011c240f0254202000c3c90442501a45b004246c404280400744810681400880211002ae701081000ca81924100104881020a4848000202b705261062c29a00a382100a2c4841b0406005e04036c11043140011a414a06cc81409000883790616082a00603212216a9006c07c802a04080051d87800032d00019000214820cd1034284465580c15c1854411d44818430d010660800521218840060024b62881008064b40018501040519c0220420118000046472003a504002650840121882204d008184c588c3800264a31280fa0401712000502500b10408149048102c41808180b00200182894883886949605228f030d0e04014c02418428e00200dcc011001044240290089493a5e849312803110c28204002283800a160081400ab013202c07802200206010410030874030c14819210d89180108436085400c4c88682482003a13200b30621007828c80200100601804502544042900454c920e3141098382a082004400c00526805339203a210ba4259110000a58b036d543de7d88cc46f9ef0aadb03468),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x44016cc0515523a8508d0034003108100c034000464480800510ae16204059728010011121209232ca0a82001000d06091804a0040480926090e4848280181129dc0d18022a342085240802e04a0180d0201826208ad46a06694037088101008b043801805110a190e06a450514700045078046800028184a548020e2497472200e064000400010a491018c0022084ce1a1242912444452000054e0600302d61032740e004408002008161882104c81095280008090807121a0c8838e6901e208001a80380cb209080010294e0e0100021801211a1000520810511d080c660187b560a0088800300268928960480c422140840800160099281101099a007004a87040304a6062380080023ce900a20c0104904b4016543280f82608100c02003840580000345408106c30111102001090f031201624800132448822000000c04c580410102762927404a301000f503200034c0c8b000252922928248030d0402650081111019802388204c018b2200a18c019060001c460019034100950048a8058a358000881001223282210c020a02a91c981406c2019241121c45212008022a890f2203230240c04820008026b8501465b05204440462b00091441042088030018320210982150058438c2800033815009001804908005d7c20088912701047042129020b220440072921594702120344184f000480600404e018034f12109042006c222f009509414280c03804d4119020881c81938014490908dc0a4008a8308200b11240120188901030a009008500ac810d461080244a3880024480c81001098801a0a25a96a2102a0412820380880087a491900c066008b3ac24401d10c811c884004880c2124a10e22850408618552081400518208c1684000881c21f0761208006325a22f016410105428001048e2996024010a208088282c44110061208140e106000c802823d880a201031898530000311dd020e08a2800054e80121180100a8049f0685504080ae92480008800a10642c0cc4a802042614220a4040491c842c00111c18008021005562304026a1026434830905409614c08808780042c8162d060866c40380014021193104040480225a8622441822953c0c042a82630881800b00303490d0b00c8a211350223488803220008800c28801941410d20041440b8000207da0e00840e0036990a6301214a800001083580910003328960112670c002320160c079119228030a480024090a2500a2152600040004f6850822720a312010a012e42060401102d8421082e0208640b054300153a1080cc803228a42020c2300820692c106dc460a04201881111084d00154107140024987044020200d00cb08012844b1920000888440640400f420482115158bc02401041000706009908535400a025a0e842804051540682640a084b42800205009088e4384486a200000a014d50002208005284ec00624008408604e010020304202538d0242608605114140c0010138106a00328402590a81d64060451041c85222002400610251290211604000710a036ca99108880c20a22e006aa50912a0009180040043119a2502e24000a19a06d9a22462300c0c001000718e008406102200980c0e952108861c2109170850981000091045418224200139b52440010503061847d8ac288084040a0f4002c0048f0452a020801b06040018838800a0c0484d2002040d8c012008098a249ca20c18905061a6008254e40211095400051040208231000414c4a809920608010480204e0362810600040a00a040a98245e15640e2001401000421c084e404082010460835342c81040827603200120700210e8023202580088060858302311410a825e00096a004c0910811272000240480005ae6202510a208b0729a1081226181543bc8080d028a541008120020d5a120035e8068025046020020020b91905a0150930511006b8641f002023810086049410020010c90080722a80998c980c0940601840c042088601d53153a020024012e182122140b048802808550244338100000d022d4a54010259000233100e82d04010040884100c30a04c253b800803181011816700a01ac00a001446850108090181200611203652881077421048924c000008b0120247104000a1620106201e8cb480040c154010c04c640208044a0801e000482420c8400321bf5010d0000c014582019220706b509246442090608928188210503600040005e1148430308840c000280251948448d38080c640410203ca0148900c1301207d102208203002800002220d0012502281425a044000a4243e400c284012107890c90401b144500158a0487a1000682011850c0a8180114a1e0002430081115547a8414020023084940060124004411c820880861c82319540000298083c0470da34b022bc010202911900160298022007214122a1c20880a2a0800604024061010e0000b083097030c00843008bce840800202292000004083090b210009603c502b802484130594008c12380d088004102250001a60023602290004005040a7540204e940111812000442a2b58d300a58102210a05a14008b24541768c200208600200542c05808d04581a0e06001000092882100914408cd62088601280103002e418d8600007b000008a4a1cc8c021142200002021800f614098124200604d0422009480202840486000a6480d920a488da8544380203042008040a045c13922caa41b0000a0b02c5018063a0202700606025a801124001c20a50c14050704000c444004164140a854a8224cd0020000400c074186902a72840009080dc04a086008895502401248a0e80a80084c3910ca108243e100451883050127c40062a88a4000024802789a0085480b15a6140810059144001c002024b400600020eb2a048889003912c60648012401ac32245005414182602424202083425e0382e72cc1500144248040c6010110420a8542020c249d03151041042540040020e10043a9820423210c009c180a02445b0428832188200a15099011001109a465000fe01264085200040e80020d1040024b40428a8652108812024260151e00011ac525028c4d0104021021008414c2b1c13140ac025090010669880d4480a0c00b041180422c011e0446012822310080026054023051910055129000c1004b0768106a2f0c9242004b00010891028442596820543220c0a08c108100000c00cc60044b461c04b0422c1004121010008948420400c2a0988301300002823913840013000008c2a24b2105210080a201bc88023001060d0014a068e41584124044070ca0a844560419131291000163c510022909022406900a3c004420020407620c85800aa03000000000000000000000000000000000000),
      (149,59,5,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x104240048118003800f4007011e5708628400422838040c384d10f11000560064c000a1c2800820c8800100580a04138cc4ca08480c4fc00b6008824000271142028881200151140189a951000420068202bbc6154020080210800475c4244906122454404085b0c24082010041069412904a8108192704480025802044b0a1409204008c80040c018b0f5408222088cb120904590001044601c8c4231695460408013081464400023138c08224c21071861a8016a0a00007004020e0502806168204010a009220d0e01aa0cd0128171000150a3984610633a6b010000810021080036483a500000ca00201d03070e1810aa28400598cc89890824002408c00810618e1434200828844203640184258c4cca2102a10402914605420b00888050836080a0422c2030121a018a50c07000104a5104840a450826c211080439050928800218b68248ca01140211008203941821d10e1a28d1420010a008211005016a001e10142800000108080e880bea8202aa0106c001406068303844c1c828400042830ce08238209a40d0f010548470901100404803204052036304021d34249240104a300530042640a08c03904085908601c01600008760200f024080ca09421018411c000404414251540148f00425c0200c4661a000ca401802b11a94642200004884e1a0dc1884104801043202c002113188009c00c960b419028e804041e002803c00104301108408609e29528800000001d0800004d44b62a240600640490500cb24bc0800925e000009902127201949060000882d29ab448211008000210200214089640b488003088b82a592810154030203111221224201340c65282a00b080810814ac00510b2820c0a080510208c1c2a12033001301b0410021020e003c02e8d38042045810182019800682100e200f8006c088081085d48001b44460109101224049389801281944440089c0a1daac802418002080044101010108f13c4ca084144109a020491103022284100b0861090840914d8104084442a254118981428801418580237082001110110c42c10330806315e010495809004272308194042c211019090a0004801081000b10e22260018948311909152211612b610080cc4a21203c250001a240631210800405035c8205340150c05c08158804424043000080113a043644083028904a4c88002011289868184021440941d024440140b824c5808010208480d1400918053dcd009f0101900088201094048032a021160484241004050062329c870000128440a16704791139880044f4480220008227017201130800c18041193009200322e1a02e0800e2a100022000115614402429f0280874410202102bd09000034404ccb002401009b3220048220c490964890230540420858014855001a0118028dc2240204a6cd900844350200a02400906b8000a2180273c40064a00c522460050950010b310064104860a00900824d328435043d0e0012204840a50090314026d0802548441c0e8a464668000306050208880408284e4050850112029b0c8128150431041890421a40218228019510688b0318400083081859205228008121c4088007c01b180308089a100040fca04701d310108003403a002204286604c004411c21504280548002a0505040280f0000b60650993000843eb9006008912800082321caa00406202b02a5060050410129ac1022c08c883002c130496610000302925940140b0049605048a00300324621040e00507801a4c10b08005c402000040220a6141406c5450c00202124203515448801cb0d1000852002141045908383180502b0613017f86a41220324920088000524000a180014641160901048c200858a49858402268038401150008520292f1308089006869100c0890544004a8a083982650090481041610023b2080826e2004341040904805320ce0828a900115048818044b0b0048808647a4a0250800544010e00b22010d0c928d0802189040483441314000c2800125000088024926022412b0ff4064306a0500c60e084d1041420025080045869c0089154560212420200185151b01414328220100002011d0008684192c00f0500381042312600600289050349006814014d24a060000433490641a006089881a2041aca404105003052a06a02301002a9c26208000a448803004ebe1080064c8530368000780a01050502a0009500a105421c41100190330a1022002e016000840465c071029f8100042c8808600c6c01f0008811c240800a25024d0c086080010c60688b0454c00a20c2012c21048c104610540a40986ca02440508501390a0810088820503060000b313128b81c1109520085b201460480528109022400385e105610a6592080480283090413004668400548500312251802930011e7200c228000eb04801202802056110804d9b290201221d8a00c402c005509400d0821015062048934849182209002266c80401200699901160000485ea0420204117080a07ca12011435440002200042a380083a02c3a2600248064c4100c180086440274072208002200917910008ce444f1073428110a40000709ca62300501004121090344202a60090148402088004c0407c8059de500c480145809082040080d1920e8140111205c1481142010c0b0c8a440200089929048a06081136102e440080006101211008d4081d0185401650209d605010008424630122c000521e024229198080436a43442254484c460948c0032223846800408400900028484c04421a1014c086272100480d490403d46300866041a1184404440020876200d0c14008a140c8c41522a111081040d9448108484308680410a2206044490202c841141082991e478840404041100082000c12009aadc281c88011114c0a400c8e490122404484031116c00095d084080881b000f802380420b000cc020c040d102100e58ba01e00382042004106c06400660242a1c1882045008281820a6845001a9408408086802a0a531816402122422444602060154040a4d2a0e88860008968134881420020420000804420916aca5a08800030494c02724204c800003d2480081e92698050490130030122a3691590000085c000000008a54a3c83081084406104001e00a003c10100b8a04c168349801c8008c6442001a02610400904108c1d82c390890000221314ac46a00c01298002c331180201d210078940154521411010001c410c042148298081207802037080003401c03084d08104e018828132100650062904012492165c20106360250102600901004404871095040785812c820e20839860a100010a09c1910e060b03014001b0402aa020abe808b808084000000a14043c002b405004420802840021458a2c3845c20c14e0208044201440298920b68c20008a48504e10084421b208512810904529040007018528c02c2406021a2102808360850088806821503144a01042a042299918d210c0136021108a0802161438c3040801881200120848c8998cd0010a2a840c3870605c0200298000052e093600084200408000406b2e6304310ce28540004740a405982ac038582248028401020b4300a050382010070000282b400ac30c704219220818e462000113140864008103154b4621189c0311040004d1048246988822208157868c018100098801024814286910200d2000910724c0840a904a414b041004020812186d0810115122430491211d7100084200802015431eea020b0021000454ac8c0144540024088a021447200012088036801f9180908299198e410280d00400089820800a1c2800193003500044784590e18100e0a210010a308753c4070017800e000c40900121040000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-2385) 392 3748 89952 256 classes (44,47) 1873 1872 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2417Form4

namespace FusedCofactor2417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8085745495) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2417^2) : False := by
  apply PowerfulCofactorCharts.exclude 2417 8085745495 50 [(-2385,392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2417Form4.verified
end FusedCofactor2417

namespace FusedCofactor2441Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 8032658704 (-759) 2320 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 8032658704 3736 89664 (-759) 2320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-759) 2320 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,8,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,7,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,7,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,7,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-759) 2320 3736 89664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2441Form29

namespace FusedCofactor2441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8032658704) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2441^2) : False := by
  apply PowerfulCofactorCharts.exclude 2441 8032658704 50 [(-759,2320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2441Form29.verified
end FusedCofactor2441

namespace FusedCofactor2473Form13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7963214671 (-2135) 1248 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 7963214671 3720 89280 (-2135) 1248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2135) 1248 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,8,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,7,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,7,3,0x22b62183e7b92bb,0x1664400004b949012a9080404084500834c84580c046a200b03106116050102c101e24314101010882382114100528d01406c0a80680102905212120190220039952010040c1801601d0004088142b02c2a0840cc1280023c8180061406c00484501000511d8403010803400d3c2410d28a3044008a50c8cc1e103000101102101404415901210545e802d00180ee44030e0041011328900418aa2360c0444c8108120a320420301022210c0204c702800750014142c1421028c61858c00b00348c48441160300a21a2c04088292134802ac2380014005330009004d04000201a2a130320142400420930505825000028f0006005a0800ca1c0012bc1c00100488643281202028465908068c003888022104810404044a6822b4001a200100a6c0001008a22424486221a5a80041004d04c1030801800920082650208c04040a02684056099406cb10022100305125810264a00624210801a8090105004ac10aa23003203c42090aa110000201728c4143400b64200a4064050000009d60469a061413c004a2010811001c304884220601844641020026940034100444208230b8d25100010011e1a08810422b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x133461614802004424824a0b42280320024880a24003a3009085001b08930508291261000a1a010102cb0d1008c3004065099880130a50869020848034048098090034d19cc00822a1004384233419203d811000814288201c0160c8218014e41e0004601008c141004047190a2ca305b0600201480c0a306c141410449185c92020c240820d3a843ca0000801a836141484a20a06800200e170089c904600900110a0e30028a2c1280b1009cc261400640c23210a38000d48322c1404014a818d029301c82102a8463040003214e0806c3d2933290220000c58856884c818900002808c3000c4a4084b00484000b53007482a60121850024321902484410049b001980410440800a217016282800ccb54010844548800ab3204109440422c0084184171807104071401b360118312096520160462015504206a2a0000a485001c73001484414500065cc05d0091016088120b12a160402001181e000628cc08520105e130000050a044c02301a0005074800c2840e601102a115a031000a080c50004105203141e2e814c03b88008000209c40ac020014350d8940402bc142c4850006822c100031c000a484a20120851206440310c40941208a0481100a1a9868001151a1e094260a0103141101b0a90b8041108a6d82cc002001205020632c402008008cc1242489458022013910208c2d83002590a08030c044280cac10005890a8051c14d0c81144086c10408c05080250151a21205a1902530050194141e0a1a33240100302000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2135) 1248 3720 89280 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2473Form13

namespace FusedCofactor2473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7963214671) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2473^2) : False := by
  apply PowerfulCofactorCharts.exclude 2473 7963214671 50 [(-2135,1248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2473Form13.verified
end FusedCofactor2473

namespace FusedCofactor2521Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7861811089 (-71) 2520 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 7861811089 3696 88704 (-71) 2520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71) 2520 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,8,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,7,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71) 2520 3696 88704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2521Form35

namespace FusedCofactor2521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7861811089) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2521^2) : False := by
  apply PowerfulCofactorCharts.exclude 2521 7861811089 51 [(-71,2520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2521Form35.verified
end FusedCofactor2521

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table2305 : choices 288 32 [2329,2377,2393,2417,2441,2473,2521] #[5,3,11,0,3,5,13,3,23,0,3,0,7,3,0,5,3,0,31,3,5,0,3,19,11,3,7,0,3,43,5,3] := by unfold choices; decide +kernel
theorem exclude2305to2561 {b k x y : ℕ} (lo : 2305≤k) (hi : k<2561) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table2305 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor2329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8288160936^3*2329^2).trans z)) limit
  · apply FusedCofactor2377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8176203897^3*2377^2).trans z)) limit
  · apply FusedCofactor2393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8139718181^3*2393^2).trans z)) limit
  · apply FusedCofactor2417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8085745496^3*2417^2).trans z)) limit
  · apply FusedCofactor2441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤8032658705^3*2441^2).trans z)) limit
  · apply FusedCofactor2473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7963214672^3*2473^2).trans z)) limit
  · apply FusedCofactor2521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7861811090^3*2521^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt1537:k<1793
  · exact exclude1537to1793 (by omega) (by omega) pr co eq lim
  by_cases lt1793:k<2049
  · exact exclude1793to2049 (by omega) (by omega) pr co eq lim
  by_cases lt2049:k<2305
  · exact exclude2049to2305 (by omega) (by omega) pr co eq lim
  exact exclude2305to2561 (by omega) (by omega) pr co eq lim
