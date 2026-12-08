import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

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


namespace FusedCofactor11273Form53
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2896530881 (-5655) 9752 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 2896530881 2244 53856 (-5655) 9752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5655) 9752 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5655) 9752 2244 53856 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11273Form53

namespace FusedCofactor11273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2896530881) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11273^2) : False := by
  apply PowerfulCofactorCharts.exclude 11273 2896530881 107 [(-5655,9752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11273Form53.verified
end FusedCofactor11273

namespace FusedCofactor11321Form64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2888337735 (-3129) 10880 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 2888337735 2240 53760 (-3129) 10880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3129) 10880 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3129) 10880 2240 53760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11321Form64

namespace FusedCofactor11321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2888337735) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11321^2) : False := by
  apply PowerfulCofactorCharts.exclude 11321 2888337735 107 [(-3129,10880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11321Form64.verified
end FusedCofactor11321

namespace FusedCofactor11329Form48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2886977837 (-6721) 9120 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 2886977837 2240 53760 (-6721) 9120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6721) 9120 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,6,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x120201400690224cf81012831004191c2800200a03419100304c2c0250237010222004080b40a4d310005c80c0160804f00501810017511842a083001246418200584448aa42118808d070602288e40240402313040412b002424705a3042102100402458cb0252504d084001082438e07400800a804251010840108382d4c90a880402d10000ad09010ac101121118000e023821042116cc80200481021a7120022084246689041611088280098106b4449804a9008121104461a0302006090c020011d88054054c00003211840ca8120c01943001160044280a98f08118324800388281a880868000c270d84d102158124038302404112019b84010016989604201c020aa40902100a604424800520bd0a01a089067000e006290c44484b02c0a14c3206901010210f210410800c74200229505221529019159880200135c600c1900281410a0042251002c4822320420104a83814196b2440002822c810005904268c0408102015141805c50582004b01c10234800038988d42001849a0840e002280448950451423d0601420224e1020100257c0450024c20e0568082190800608a415002601d4850446000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6721) 9120 2240 53760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11329Form48

namespace FusedCofactor11329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2886977837) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11329^2) : False := by
  apply PowerfulCofactorCharts.exclude 11329 2886977837 107 [(-6721,9120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11329Form48.verified
end FusedCofactor11329

namespace FusedCofactor11353Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2882907729 (-5945) 9672 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 2882907729 2238 53712 (-5945) 9672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5945) 9672 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5945) 9672 2238 53712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11353Form52

namespace FusedCofactor11353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2882907729) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11353^2) : False := by
  apply PowerfulCofactorCharts.exclude 11353 2882907729 107 [(-5945,9672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11353Form52.verified
end FusedCofactor11353

namespace FusedCofactor11369Form37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2880202281 (-8631) 7400 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 2880202281 2238 53712 (-8631) 7400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8631) 7400 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8631) 7400 2238 53712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11369Form37

namespace FusedCofactor11369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2880202281) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11369^2) : False := by
  apply PowerfulCofactorCharts.exclude 11369 2880202281 107 [(-8631,7400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11369Form37.verified
end FusedCofactor11369

namespace FusedCofactor11393Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2876155987 (-9825) 5768 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 2876155987 2236 53664 (-9825) 5768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9825) 5768 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9825) 5768 2236 53664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11393Form28

namespace FusedCofactor11393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2876155987) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11393^2) : False := by
  apply PowerfulCofactorCharts.exclude 11393 2876155987 107 [(-9825,5768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11393Form28.verified
end FusedCofactor11393

namespace FusedCofactor11441Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2868105863 (-10191) 5200 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 2868105863 2232 53568 (-10191) 5200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10191) 5200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,6,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10191) 5200 2232 53568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11441Form25

namespace FusedCofactor11441Form71
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2868105863 (-1359) 11360 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 2868105863 2232 53568 (-1359) 11360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1359) 11360 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,6,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,6,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0xc0002805000800de412801201024900106408000820000003054080800008a000008400010464524806211180c03020431b8119180d40d6c420420120808004210000480086030c46c90490029402d0498007300882080000409000401002902000804000020e0800002020020840408010008810000808180003290ef2940040044c0448d101894202100004900005000401042400002088401f80641ec00040400a010500000679131180022220106e10c00142610c008010280200500318882de0001580028001030280000132113c402289041408204b81891c088046801c889448948914889c00b100881c48c0e90208141048a2011e4426400000a0604000a000d40003da088c600500200a0400801843214001843b0402222000c4644f30000050402801010001bc1300fc01088200001210401000500004900004202148c04589101910010014a7b84a60000c08080004088004008101082002020000083820000100800204a004010004810000082088067000c905a014a0049049b118603080090000421000808240210211b581580c4c40ec6102060180c4423009251310400010800002880000808150600000020800081304004920402400a413d800800500a000180000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x38011d088240101425493204257062c4fa8192210604289ce0420004000c0219022622030611b08dc860020208640881452492488224381c910a2a01c10a249861e00a040b008450021820191100c018811001463425e21800d315020148b13954b012400210205465edd44480028022a02c14020001c30455002800518011102000032442010138108b000421f522027200171041910100844890210601228044b0007203ff08422d20026000010698208028800242040080608400504d082410a04510428200020411440401a0c010007a4c000c0012013eeb810082e4041015810e32c12096450301a042009002181813120092628c52924e15240206a61115510224141aac10523e308074100012880c016168465696180400a0309290000050118008040000f0984261001409d000022224308496e21c2398000c002244288000c9802c4018020802451000262a38ae20a02326bd114a8142a010909640439822260a9314880c2303c42b188b53862914050b1080c40e0701e4403035c8021210185a00042801692e448050c2c86a14c001022460080001262188084cea33ba01f00a0c6484c812616a42224682405602486b041ac12491c2010138104080a60026000c080025a04822058496020000049e280c068f0604a0140202a28d25c0601f8a008004290005416018e86040c80000080c18d02044f54301c0504010850421540494b043b32481300105092209300a000212100020d40808022a888290802788538c80000000000000000),
      (71,37,6,3,0x1164729716b1d977f,0x1020a1a70809a1248010024a244834c350047024c0a110288101b0102882c12cc8410184516100e086012002795022430508044a381481008008838e4424d29282448408450a10dcd000c088406c650001b0114830000560ae430084128206405139131000c0c3207a01180e206056c01600102f042a12a084802086885670011480270124804610c48843210c038561020cc144e03000558510a280a58804041124da0210280689020014500098b10622f0d2210111102014b9052050a0840188186e0b01112f168003200110387010aa2005080f0000c0122201456f29000548e00140091167b2d03531104200002650830044601244e206844044540948432c0a011161f800083093009422c02022cc821050812960180781042e05080d1104046024e44991c2b00068050500e5002834864009840913348b121004c0448112301a0330a050045010324105b642084032020a6c12840004a8ba02281901b02022ac042064401a40900a354d10604018823a18108500214123b0580c48104a03100e40a6a10212c4186854b010084250001038304550194c01c60500454d804050205401d8021006ec561100401531d52000a000088588a2b86248216116a40182002813088001130c0d48a0ab019240a0ac018a048450c5300051105030b44d86003b0029080811100c20d082a12101e010170888c064530a060983008129239102024000a00868c2ec234000121039421d7c01107024184658840014243382c24520084088a41c1888ac8140401004aa104c11c022b4040309a79420002228411084a0053092b081b08aba00009900862104b610158844d800032fc028251010014085e19000024e00d1060fee9b8d68e94e26880),
      (73,35,5,3,0x1eb22c742790b8d135f,0xae2c04c4848c80d1d419352934002c94ac980e882c8d0c2c4d045c00526964c9326964a011420519231262810a381738182994181ce8141888234330b104460c82864b259a4d26141100fce20078011cfc02c0c60b022440d06303a018691a8056258601708845e150a87a2110c8b71600102001a3b4568072909009094e016b42385001e0028710b4b20938870e11c904d04371a4080040963b09e00015d4bd2ba80007775440209241008abb9c08142d801b428103a5608131231232041a91088a520db04a511088083fc121e120ff040162301aa6065580c4682784c4f0003c8c879012114540e702a28848d004900bfff402480285308025c93a4010ca31600c190cc260c01a3b440103700ec08022dc26381490024a07190c3b4180b861d0182dc02a514c013200ca295104094560db06a29020ba6a262021011915973d8222a2204454441bdec1115110222a220de74d44c404202322b2e0204a2b06d83514810454a2980264019452a21da0c05c30e80c16e084c70292004940e321da20081b8076040116e2c018321984c1803462984012e49d2008651a0092017ffe80490050908a2a0738151442444f0989e00079190f20b1180d53032ac062340107f8243c241fe080084452906d825288844ac1026246246408352e040a16c00da14081deea88041248201157770000aea5e95d40003886e3481000812c761259049c438708e4826868470a003c0050e216b403948480484a700b516e2c002040034768b84422f0a8543d108864030d23500ac4b0c02e06305811220683181e01f9c400f00239f80441432592cd26930a088311046866162088c1c0b9c0c14ca0c0e740a2840a324624c50214602934b2649934b25001d10591a18589a08b80c9a949a00164a564c15c580989091901a3a814dd38bd86f472eca0),
      (79,28,5,3,0x130b409e755186fd2f37,0x801002115c04401d3d004008090000ac83a99150500609240e996100140032282042a261a0808880581825295010001a11aa31a08a1480410498000200100062b120c17704020f04a6402400302464140983a2480000e220588011c0014004b304c1b188c03102511a01486004440d01c40860e401105444620b581000cb00042284820029008a8a940c13102048516148a20104020c00550290461c1a09c0220410501221219c80011000416a07460418e0238048a4209240421a4040082383d0082801b280a010a5a2ca2025090001c0e250008d210a04110d01081a1002860f1042301a102a590001d090088b6802405115820090819010103c268045114805b080048440c046b8020404603260262088046906066da21000218401880b058920260210409109428000a254c0126208b02084085a00a811b300240299005803540e204811508206048210a1a8310014e9006a130884004062000b890a000810a13e411230001846218e20228024874800184244b20c40081001300202f143b880102002600405e2877001243a4000c2122590602246000308c431c404510005c485000408509f2029d200d42611080080ca8410302410850d41880053200b006a81c409021042042d005408d9801285000144a98024c41160582c4901301082048848c0cdb4420004308031020230193013104402348b6100090881808d70040c808081e13402288a40116d00480a22b0401210180d08152c8000e848041a02103420050c1e20840e071280046908502088140214b4594404a12000200411c1e8041400d940470091484124808434800880020b503a3020c7380440820a02442433900106002a8148230e0d0426204090a2c2914402091424100148045454a062888c416b020019600082220680e204307200882311806204a2340290c004008e000a002598260d828130744900001c440b0107825320120018123204002000c5624182ee09518d0450a4020824c0000b0304a52a0200034230191410215130d0404440a00c12481d32c20028020040480005641d4c8a900200422b808803a7a0130b409e755186fd2f36),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x34126a421000391c008209283803280010950c090040d4d08010080c820e9428091090004e5005821552814001401d9000e524004e15508290009280c00120a8192c910260621100000102300d810a48251505900c0002a410d23c14100000034251d0b30001d6021252804001aa308103c0808210480223125430e100501205c8410009a542082001a08061c5302a01281828292011d62910800004234d40860401203020349210040221aa0e8024e0020c4348891041041100e058201000c2804c96a84076056124828030100000d3a102a08e0040522500820005244e10806201121a00c30600aaa4224020928080122911400c1850d03083694a040080362020233320c3400908b002009483207594020650800520800180680de109008440915000c008330511508063484020800920c9051f8448018620801148140069c1c20ca02040603ca0c801202808100844190e79400480050f4100400834813320390123846241a002840031041020640c097800c444cc6480085003481c02081422149400005140b23909a05c303041180a0000cc8080406e20e4a200888000d404224c48230047410000a0a600092162a884a6c004104100711028515005406050c10276300141001600888b2082c2051088d04851000208c98238010b840424314210340240214002e409062241042c15004ac20810008b80498c8b10801008e2a04e08090228500c00391419604012020420b0b8800a0050875501000041846024c80f200118100e40c400290d2a00d8200408cd00282242ae46010c040064028a1140900c173208e180011020044c3b4010c40280810140600a843803224824280c069548004141048005898002a8102004c1384988e317a240b300200c402000150b32e011400028288026b000010a0510d80330301064422002a81c2281252a124000c005430084e6020536202348408308802041c05241200a7648400081010434610d0a044e0841108344092a3001040c852104400681119920d4100c80a10c2009140812a601000219220a80110024e3b00000548488524940ca0222200904a30104220ec260e212130204016c804003208a8409149394009000900b1088003c051d8c000024c1428027608461040011901900c40810101f280900c01046f061a811400441006866442710041045978c57f4ec8d015ce164),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x144893101200540050406084c8c101049c048004b0020068201f06894010045462a841c3014004822c00412540904600006422818048b012805108100085dc80f123261802aa81605100c5058628806027c0140084482088c11834a00491004410e400012126004a50008202285048315d0041040a004804e850018a8ac60403a80c202821a1124501b618010c004ca5420d00029199118a04f0224620c002672cc30220822a488200d0821075420206c00814201094a1800c020910904580944912a0804104040822025a6311203641192006120430502022419844820029420010ca00208186481a100445c60000c2a600c801102260060c48829400e8521e2701138131407200600a350808987100080040832426840c12c044008796708d80208008027270d72c242818100b46200082b904252584a52048a00ac0a079a800ad40380160200210707631c34244089e660000462692a841089020016401a2900402544c620c028820c870194482a442900024030c49120d00848152c1526008240a20ac8a4500810c40c104841310202000129a0214e92896a81238a0904d1a58340404b0080628200921f007040c0004100a4a1480c600300010324099a163000569010021f84442100a00a483411a2008102e84309c027a000058c2602260e04542d2000008094014808000025a15103832203218d00002f201c8610ba0408022c41609280280421110fc200404b50006342cc812604000600318094292804100018107007c248020a3008069010160d2c5904828e240ab48a4b94202ca400020204641090418118408051289a82281208032541a54090805824491860120004a112a0914c07098208a018231915201004a2c01340020488410aa4b2310000333c88112161c6370704200203400e015a800acf0281a80289025290d252104ea080023168040c0a121a7587272008008200d88734f0801101a41810b2126081000800470c88085628030027014640e440723c250b8014a089183003220440098032a1800031d110042c0930c08200298400214a0020910cc122020506102430024c41360244632d2022081010410082a4491480d1048448201800c2948402140801b02021570420858020892a208220619a732001823122079028c44cc4a000582152990018400c36c0512442c20a02180ae01031a8a8c0050b900900281041005d4609050a2020800529003242400013841100449002960c4188820910801401f203008a30d05180450340aaa00c326247809dd08004084500a4068900c0a21300003104815241001a2090014061c10aa31510040148b07c020b0020069000901c904041899083010500150024046489140000000000000000000000),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x2060300222601e10a43ce02b01aa0580234802a92b01072288381100fc90092b49002282c00273318226d000810bc612321000018b2de5118800420c203083728860c000175630422a054a855c0e488893041000008000012541c162f80b01871792e8440b200021423810432b4980c0a02000005813413c57448801a434a9180c85002644c00140108bcdcb12900d02162bc0228000a80460a11490b88120246493900c44d400150411c1a0114825900a20029036209a022aa00022c104e40ad48a1e4e13010e0083800041064a52419d1206a4009149028222c800e00011219b2731602400841058a01482990083a8088a8ac0005d10c460860044144324a410382008d104034e19186807542a0c6c0240e004805808228082648000689013549e5743950a594a8041061a018101195e0023019088208033b020323580824c2001500660a0a3e84908298c050410c9d04800920300201bb80104f5110024805422530000426490038e5240a400ad80300f090358861306385180092b19112228882122521c46106020225213085c0d2057a41500414800c01f0822400a1c0280716cca0009244ac4412480d874c0432007130621820882a03e11040c21938204b2820a97808a00024841007020d65450080c088ab4800c10a480402452b320006430233031000160d04ca860b04900c411340a00000c5c40c81c06872a0621432402c280511c8c1444910c0042897a01a080b01e6012500a3e0e0000255310702208056e44011920140db40020004c413851066813905c01940b21308010838d8c30aa088a8882a8618d8e0840086426814c01d04e40b30450e4119000a0016d814024c40113b500822070465520000383e280524013c068082c02f48a10018449114189c4500a1a0126142302af0b01c09811d18000028164411804906830a99058340004606620613000266a51201009284180096a8881808051535820700410920002880f4a820a69020e4c21810443e02a08820c0306470026101970d80924111a9124800299b4700a01c2801a2087c01800941005412f502181d08642522020304311c252242088a22444c6a4800c50e3064308d6048780600da8012892538e00493210000652215009200445790400eec02006024800905c984105018ca08490ae2828330054002192080d6268206e600820884c062003d4c0040c02c304100a94d2854e1753c9564048b0000932080a2180d00900381201b182a1570030c4c3960104588020e04129661141100308311845d0001a8a8880ae0804ca094028d041080120346726cc244000380092220a049448012b0245cc1256930410000e080384064393c0895a8139041a20002aa202c923604a0022804d2094402c1c410540015911804e4931202408e84944283100a8000a201e834205804a469d9e88401400191320050980c4a9612c00891f51e41640d000002028180c92a61040e2142000268110ba4f470c0680fa341c15240000090000410648889381d50a950222106357400018308a760860618210008c453da68c00004242431e8408005b220c6672001a0a200496a48049f80440e08a270406a4aa0096200d02ac06a039e12843c0322200603023eb628b476067981b8b451b5e),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0x1010400232219d01458ca30020305d304350040888000856002820126ce1140930046018000654382008a618100c1011a801989022142204d610464264040142c4700000504040332700070f0012e0403020c8ae0200041a94a1440b8287a4440400448020301941200902987a81101080684403105a000044328c03602218040168001211324361412a04500bb8400080009480510668472076010c202011168002c91c0038401ca251402c082434084118401282032944000870422a440e24282954c80010ca2002308081b0164048c32dc02c400100234108a310308000249a26400a61056100041840c2a0252043a05a0408100251805880878e1080a0580266050332b00046090607024ac4020121011808850d05948b641b208802008403210200504400040196e71001a233022b905070c00016402130078006101008660813411020e4181880f01882000a3146820a0904410001010b9500426c61200a8708410488502002b01388030a30012809508047100352984a122c4c2019300140cc20c5300102984250280c04108ca80800c07440c800390194440441c02cc0440434201e012010bca080088a1800480021111a0262a84b02440013110d618404001a2c30c8034940ae50838481910808020c0004040092980c3409c90c04e0c0620a84005046012209428484ba0e211001016401340002a5c5a01a4a0288021000291401cb810000808ac0a24a0014910960094044310145100845986212011003043020a1181506c0533400c0a000d2800915686a008060830188001072098604058a90503112894900a218284031100601001230436c60444210163000002a2150751e00268b04100470040c0253240012210019ddcc0042240012652018100710441068b2003c5705422a00000434042111031b6106240040301446010a0c22804948a446050428d01030c827040008c0608304802b0b544800a580028180164501b0540c4282061060044025230cd108045140461101480340449400292281a880800040e9c0144a00042008a0292c02d1d2a00016401340400442382e9090a148224031050010a8230183901849c816180ca4801010001c20080844c090e0853a81496009861a2c001010c3584464001020690aa3202c44420009000c288800829e8402403c02161011419a01c1101114c04e000981150180080a988410180a05210cb040065182198140064c02191a24290ca56004710085480a4002286008e406a002050890410870a802431b210054e84040004110482820b1462800208c07808c0c138204416408330804043040f0064201340001870504ea206622c00473b4c0100011050020426010802008826c136894d05850880c4042402011a920703048310006a6605033200d02808438f0808d00c5200408102d02e1025202a1810c10004350432001322c9200008604628841624040011a01da6189013406c08086200229840009954a0a1238012a21070800114a6020a4010cc1081612081a0145229c010e001c49a000b444020218403702510b30450094800080010ee805102a414361264424000b40100c22036018a61100002d0460114b00840440af0ca04802414c0402009100101112f0a0e8114294ac1000203a8982060103a400f87000726601010500000711a14010132131043590221422048cc00ac40418040c3288020e1430000c0310064814439b24020a003508000888100561065d0642006298d1405cc22620010405391b7f0d30552a832c3fb6272),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x1a0040044021f08bc40a80526016422a8180022301008860b550044231004c1020c804b001780639410840464600b4022888c8406067080c00850460c01041262003830040d23800010daa1000e37974a3d2001024004200202400563980102423020303c301c00a540a116b242600881822202001c0a143d0040805800824a13050226415400320307c0003404000005408528a23200d104056a018304281408420540a00742a9871d41151846055106000209001103300204420448048a87509680131407c142a8038004b804040d214a00912502582c08049c024411302044a103164704120412d0010210794220094e900801c00158a0440130075922009280452a0458841081084040041ae81102840ebc1001111288000d0417000308085e128080200129f80282000039908048110cca66041a61014c80888988c10040266201488d003204400b98026230a580101c2020480520802c45a2489d81d11a01011103403094000481096508104508810708930c090920050d2022240a9890248a3000019089008231203a320524600003a501100837f00118044c0800441524531220c3286182080259a403384420004921ac1106cd08ca820013240200c288000412908b090f800c0092104c019238268432060008200023003986510020892a248100354110ac014248889448a0914445002404000a89b1c2460010308221050813400892412460131910a04c2091244c001811404810a32a60070160826a8840b0650200800801818084c230205445502980080304201d623008002116642044033500200007004000c231fea130047588022854000d08202130000c600480802828274b4b0048c04a30025281421014140cd0a021e434290081105840024a4a42032126085a220000500269448c000132e0e051020a0706803200500812830184a14290209070914882012001522c080ca2124859364010041107787010820008c0c1d1428951038164880100001500051180403029e04138062090602100c11e9120608380381014101020b90951402828203c624308412620a03180530c202618010614238208c104d801a401870280820003e302c241088248101223188406e70100e400011c34028aaa80054491a00109082880244204860d30460083002b08824200281292211b04b0130524008a094475044014100504432200041149649200a72d4090901a2b9014109a02b080052008001658510240506c422420000105012a82c80004018806805ab0221029044120c2458049285540a10497a0c4108231808084b000010425420414401207840016a0a404a16002244442f000e030014834118100028c8840c184662c114523500016081120c000c09a0021908c184848c0411218404c2500001640902d684253cc400000008046c061470350841894200004e20066464644051d80006a01059280a0c0c12610092c121015281d00c002441422b10a01684109241090720282234a010100b20400000016001af286432937800b1c804204146440403000079a000a183c51008021020c4009c8094888c01270a4050024000c41401c0c40221802a8c0841805001204808b5b1c0605080844001086611a00300684388da8000d05110028060280aaaa37008062081005c304707080a605018d0000103d916042000604c2911b03260084120340046d001028200220521e88229862804008240094304186ae20429404224300520090448d008804392cc02313150811006006512024182b04008409f418051006492208620910200410442701705082d0241204000504098414024a31cc0c2469c7f16eea4269bda889701c68),
      (107,29,5,2,0x27816ea9821633397be6a897e1b,0xc0862414a3023a881042002009000a522e0506004a98980a08840425480220404c90e1401010c0e041d0c0084902089500010e1028c45094041221420c04819088c42a0c8002428a0410a818c35890010000592620479489402000c832888e024040c3854210d8254001006000846116070089012c09a82022004c21008a4e20400482a645012280b804580cc3004184400094140801645092340500822a800d010284480878c032000119b20112d9400252a9050009004838004840444c1c202850c01b0050023180184226951c308001120a00022c9284a2d0120b390010080a28100819424263048088050c140008f48588252aa2802d105001020040a01046901a000f2050b080064a0020200249008f138110ac6a08800812003450008622a0cbc09a02080494c0f0232004c50111401407a0206b58430828044000c40120011204803320bb4882c44100101524d4010e4c1059190001000210c6e0900248806821c014a8010000c8004a2406008012b9ca1281904a045006451008031710ca020081181840221e62560180314000262c030829c80aa850540900000520a160011d80004c8d601080c021d8801833012020da00080470082028a821878040040c1338090406520462d0808e40310100040c8811428062868a00010688d0440680060114407010206910520a90010e600301088002003e2b24350025d005a868244684420040060100c30202042a00380930a409c8412a0341408500000ca79508400c351a81062c80000008151888200285158120000a7380c6824110201065800181880400030df128840004150460840362003640d8c9406142600caa294006083122005055004260281005a0050b220c0c0292128684010800804a2038d001091018d280213a30284410810420030da09600d281028c152000a050883048c6b0a888241400802244324a200389880018a014211000240410c882210402f45814884a900217110401081400880fac21081410542100001134b061b30181923b08581c008000208681414420414160020612884181822885482a105c0002608090680588300c2140120791445002420045d8b8e40008100016485e2110a28000436040037420341126128204000092802a9006000a01ca39408a0c0008a19013e8828049880c0a0a0a00809180009c800708c30239548480098e12c880206000e820208902824911080a448600d1460408820a4500018478902300086ec184120301820a140109288149800204404c446110402605302698040696850110420e00619229102a84900140526012c033050084806920c800198014148209463221416400c9088114c04430044124881090c40498522d82280548040689481501110cd0486030050000d06d0c081e19000d0c0021001001b02c48004037001438b01002925061128040e41060900803900e0192010444e910c2000031851447c5004000881c26003042570108203405582ca0a4301004400928020581909348200720418306402162c104019898590080042211020a24806f42820005020c0208c8d634800510120205e402044069025404001681c2401700002241725432460e088900c21410020048422ee0814082c072430000440a40015800d9a180529824002080d004684001927624415220864000011025401402320810e280740c06002108aca044100d0438b00914118d781082c050410d100220808080004404c012100405592a43a72010006484e2384280a0049c8068d1d3a9002084010c80201b0100c81302c0c18030a01186011290340040510a884580326002488d0680c801241a84200014013720904064040078805881084064180d841e9002902040600006311ac0300b9002cd0240a6a02082804280000250819008d440e190e48882001494700d8814c11c901200802160c0014844110812407004809c814c55c080e8c02001108262180587e91567de9ccc6841957681e4),
      (109,25,5,2,0x1752639f4e85b003685cbe7192bb,0x100a100b30290050290664800002126080000a094828940c0c08d3c913052230880108200021940b021e90288001414818048011001160540090042002d320610012401e041190844a980600810d0442698083ad00200801006202c80942c200002701400d6810324a00a3b20820142100d80614140883c0090202020816092002c643001a1e844228600161007b3196100080f04030432c82070844082026040041a040988d6884410002090e1040a821580c022910194c68024488500924c0410400144a23130100049f000a045740400480900340c2826800115680031848084c818519480801d46401101391020320c44842208811c292003022a1023030141349411685240a00110000522e2880810080920aa451000b0918020010641a304202a065200030042081a003a01872a5aa10091881800002260482090c2806f8240330508804222144902580c00085484a080810448c0448004041208841a21690000249910420888070800206416200310247484064270110a1000040c100d214040103101a0a1002228004828014fa08911c811222102880100311087430003a0229180140a0200132212ad0a5cd08200004a92c5a0129264031d8003024000118388001c02010810429884081a004045027288640851b0000c0008018908824070001c820059190200016008442801ac914e0101211f8611b00044000e20062020028e20207200300241878a006220445d50a32a06910024002000c3dc120a4000c0400024d01901258b4609f302c02ac0584098408a05031180ac00209800108406a80ce40005110332640108a8808800ca7408806c00804501118169660120000038a70823410804020202022089085403362800206089c018404671404898046084146b16080005208000a000810080c10a222b4c20420148480802170003cc0d1020008f61918544584c700880480c090036043408441a07020c5152440520242c121ca05a08608c0110020a041db5354214a840110021033010801c00840660420044010a94215656dc10282004401883082d029c241a1202501125451820702c110816103600481809008807190d1150c4c3788002045819e000742008090d402102196a2228418080408002800082500008346b141083100c88014731010c01c88302000a36601d084882202020201008416208728e00000240334b40c44051008019008817298008808a884013266054500013980ab01084000c82001a00c4605028810c810d01aa01a067c83168d2404c0592000101800128241de1800200120044b02a62855d1102230028f0c120060027020a38a0020230023800110006c430bc42404039449ac00a1108034002204c4d00209c000701208848c00800180006c5081308a7205101002c08108ca1040840201c0008e0c00001206000dc601324a402d1a4a9000020859d285aa422640020291400c4a202e00061708446004000a042224409c44882f9400a09004a22004282c046040101425804181000042844072130109712046002341302000870088821044c9200004b422c1088241010009101891040808290950800180d2049142201008850660120fb00a1848209032200000c08c48042ad2a70c02e082c082100600025302a021062c130400200c4868004512a824808040808a3a2500004400281250b44049641406062042a2060024a1c4088221091182602044e404401315c008094c50c09908090c6000b546000b20a181600480900101751028007c90004064622914001041011248050891200b194c044a20180d420a81043848200041108b588ca102c10010320208110870209a6006010780800434c66f004340030a2110bc2c006131a0024834082060204801e0881414300d804214000826e2802926040b58014072001021a14809a02300400802005ae000cb2110584080300ca91084c4143c012400430265a002100480150344004400900c094140008a04bc206814c200020840088622506441e5881818148a0948280000832460000093304a05004a06680428048ad9c60b17a4ffc97a3418e6d44),
      (113,73,5,2,0x1a75e89ae2121f33e1211d645eb97,0x200100527a010050112819600b8009800080c22004e18f510022e0000267016118924d40089820014e04aa10f02a8880900016032b000004024fe0114ac210930002141374000801052560a047004050986b041c60a00102b4c80227080a980a2000111100ca15428333901010001048004889122273008208000405238840838415550200c844939e89004010000e0041082e0040193149044468100800488461a44f22910804ad4a0c122085008903000a210630010b8a9120002260a111661610000101804f0208c9081004c2042009a81202e0c040801491004444811821414020dc4106a0124c2012303a51020a04301010404901098743e020180129c203080601324055805901056898097086a0ee6464c00108001490121004b92208a282c19421042a38080000b582808c20c018091d0a2002130062a81563002240081c42cd086a821220808430100c2728d9260549051098020c42020008286620181400630300900e42801010c023e00e8686400011860c801470622286919a4a418a0080010105009100e040191c122b48420e420108641c01a82c17400902101430e23000c2000105044100807a00818101090904f11d081c08240090a002449840c801840090688319a92898004408590c030014d6068042a7198080430436680980280181402a0205eab028d08024a14a8842aa40060004b04000d648439a20a024504069d100103049105c89a00148b080058008cb6121810e000c40040c58fc238041851a582810454090251100159d258405a4444401804a64c1100443840000432840a08c1350c109023213a1102009b022500a2266a8805240026710280000a01164d0a99022121401068b00804f008511611028281e822102434800052111b808466d29c020e45878942040c58010402821225805911029024b832038a0920e0148104020a104806821d0824011523044124004406012700a0b021404a10aa4d50820482018010900390030084620000581408168001242aa151000100600b040000b1712a14e00c03d3005108d0e800a020242700f222c0100e914c684300950125082a040d05184198400709180003a00088002e0000c4870010cc10c5058102a0852405480610b1944b80401a2278072120202800b8588450065e01803942a474680001068030040004542aa124000b408140d00002310806004e0048400c020902085592a84290142068280724030110012411062544012085c20b00904282010409403824828e0260e9204a0444d00d22420a010400d18102148f0d138201ca5b31080ec44250000961204220bc0a0a044344508079008068b04014242204ca8593440280000a0473200125008ab32228052206c8020442e42620484185641882810a61000010e1100441932900c0111112d010d25cd4004452048151040a0d2c50c100e21f8d18100118003840c243698800d00086894002c89d044906040045cb01051202822ce10935800106900030012aa108a9429200858a06abd0202a0140c00a00c80b3610610080cc72a100b035940060184d0811000c8a4acc608b048010c009810c912002848012081c085c479048484040c0802f0080411050400021800623861404204801741a0ac01c130840213821096a241c4c0103804480504040008028c1292cc4b0a2230714009830c4000130b0b803e201840400a1380480606300140c02330a0800202118200c84504950324d8a721804061080822420ab0859a11c0801220063540aa300642002285c480c01821880a0d68000080e2a104214c1a0a288224e90042404940008400193133b82b087480c8b50404d00d501264030086021ca400c0203e170c8404901040406102820452e062402192402b0411d820141420c40911100449400810183a0240ac80210219004084988207900c0400004343344428322000244a8e840063042280060488050822418295a900844a27912c310890008040b111049464c01003a084100380004010048bce491098020555410e08108e2501000082080672224488900090400040404e660a154298044440002280ca80872200996a04002831c106b0c85010071028352504008001764142000648421a94403f9201000006a603400048088aa07842a903940020c880159248c434073200003a2004578c3900221808000c800e8034c0a440500402f2500400200000000000000000000000000000),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0xa46e1c2290410402a009a608c1042540266101474a35a04246900900902188b50000190c225092a720020210c082008020c1e34810021901530c40711e42023000080208124a300a2113181a0a442271b82000002014300d02c043102410401000113200b26094080488824b00b40c0008c82d0295c051ac081aa0806014242314418c8a019028a000262c65062840522020080c280a400e20126184c07000c70402861260c2231130842060c47141529c5422c0008028080060801900d13802310062049a00344925019e410284801200008212125060822c5043688410e408e81e202200292600121701340d1d0a228006050e2265120044b11508813037484003226a079104948106a0080263026050110120b42784a4c800b432008c00466161007808000229d268526243800112e060004820a40a0582c400ac40ec0180e43d4000500d009003c248412c202d0958290200c42140b043c085a84d22a47640410082009808000880400dc1221112441501b10240450a08000688001ccdc425b010490111d001840003d0507c8082487098000b4ae0810c146200a8082151400720890a030a000000493c04a0021060228088048068b24210c1184f0061d20a01004820802208029a080a0d61a004054c201de8400868c002884f05420101408303c405c49010900b5435980c604044808229480998074240497022cc8a500443d00111105400020003180851d30c83000800f2604146400174cc624422c6044ac8400c10c20090646160fa00c3608392001012289068245103050002842184920b290122470d8902a405000021234bc831e2108821f420842a4a046282308001042412135ca02000062080023010cf4023c08000032680c00090b1a0e8092a2a008a501c904400d045478800160805412ad531820080093286c006401138006001801102885c6006806008c5122c11942ac41200ca2205824010621aa515440004482208310004c1124a444301514102030010800402ca80ac10608e058382023832a0100701423030c040909812610300111000b65210124490c1c0ab411840001a049760103040081d0f8d15010a41945000102b8c1081001802a2011001c1a3040104e035421229d726a006004906815884b420000301214418140830901032801680442280462004284231101100000150c20c2e9618028420d0a05001021026320283020001864000a2423821c0204846800c0e01b0002006983012025074086050e00001255200016035124004620a300201060080c309603004b080440f002200640ccaa711c0144200a302811105224200971182028ab45500a80195a6800142004dd0019b80c2081008130804027888d528005884ac023091164648002804008c031c9600070b4a0100a9812480048248f0008942750442241c0148310c0012001008484d0d048cc1100001210055102800014352082a4c3010150121808024181402ac21b015905885a480500008ac8224064525412112102c809220550822b5850142c10902c06501420901a4c5a40b0b8d14194044108282180004811c58d148055c6022070851e20420d498480028051018805a5854482a6430000723227823180008206481a8429e030c106224971400242880a00ac0ba24001000020e0aa13008020200601ae8d1245704807389000528c4c0009800760c0404000258c124c00921486c8ac2700420000010040400246022020c1ce0460468e91107916ac00600000040502830a7055380004941640e808242112a2828a22092012a40061224d8144a874c0084904442cc40cc1652001044b10020a0100489178000233389dc2c0a002011420400031928326040181020068904a0a1502041403a08014f0000094900221210de80a00140a3812c2645970040509208c4011010c6142223c0800c25011292606520109e1120087400234003104410005064484a1e0100809201606016446918111101828048612300041546449008303041090040301069044109030050009110338232002249103200c141080246109028c00288246f00382360040d4001bc005c8060280a385204481802803088115aa00080802850050809080410063ca098614810000449c9000122108067002911c44009104101041a25009708ace45108103c01ce8080026480208a44d96290010085b3800a0c809d1005540d10333a02900c424011a30e3d00004dd80800021081000a801a20281480004c40c2a010388880300111448b041b806880a0009a28a254d810e2441d9b5241c668802140000104284400301300286029b01294001085c0100810683301001ca2110084807026106194240024a00024448adc231028512909014040000108cc038060529032a218914000420910080224409ea901124421481420084421a0682510264029102000d8408861280f0220130a1001017000000a80142141820080a6404102c056a04e205212c2960023680028002b61040d4034d800a8804200a1449c02f00010400002c0e1a302db42056849420001003b80104191b060022028114020511810e1210130102e94181a5880800a838503460004808502f8041160205000a184528282918c504c00100320240c014104700d04664158181d008831218060000648e063346c41884001c02244360e26004150101e08ca20e60444510991300004c6e628080051080010014b2810408864b0151828021414d40025aa420602988827588008000d8029328003401064120290a080a196040104670000c050061290100000000000000000000000000000000),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x4501491080010809158020c0000542020a02022a645142002993b94640886848a80d0841100001140a11c31902200006000814041450002020b0500b0054001a008020c00444512410c002050140428a01010a3a01400808008c11ab8885c9c49c38a4001500004842038080402000b24b2408418740868045e2c6400d24030543061a80400a438222001440018019320048009c0da1221620a800aa6480ca0826803a481254018402000c882460a003081800204002040114540001448014e2841000184a800222204350844000000e0000574800200fb02480c1135105d000f24c20262a8804438000a501220800c2044040461800e4a10004041010002a4254000810120c028e020940b080850c28a05d4535a04d411802184993885b00118c0d94106f8019230800ba06de1290801869e0002c60b1008020818242811a0684000080340c9010a060004000087d430101824020300400c56000628088aae42401b9086322c01a86201c38210429c053828d31892d2410123006092760417947402260005a320c8620020e82022a12020ac08008101008a00308b18f95820108a318a620642108848c2044804424028202280500892009080801001242a00a00248212381240200888144a4230a511622122500d0d18a300a41513c61002c120a11718c02c0235ca0181851a0562642106a8240080789d01aa2157e80c102020318046b598d8260809a2020000100a5611c010048522006400210c1004080a000c814042002003013c9094002b80060004084e0212002412440300108f2002080018000c600201010014c0870a840505001210371312a59090840a1e9d40120942000d502080140800110701024abaa0010002002801841a418080040002d1d8064827125909080056234241280a0280191008b210040108200100642860a009ac02814af9a0b80002a972a020822a0180415038a104009180401200020064a00042140904721010404008801b0008420a100108440540093100120005a020c0080124900001004200088608304001fe4c0845855c4419882e60889c45040000f410a48040a080810004041044620040f0900a0188434e040021010508008460003011c6008090a38581782b0813c115060c810598610358422c185a220515019461010101800008a0a0a221280344c10081000440020040008001a00208e44744e4104991581630904c08013292cc0b013214884021113e002020401104804320001184280324044e8401119301b208c6c78253a1dbe00980430080219021b20898246c44a228200118012802400048250180c0203e00800287200000240060000841540e00410028080090e4102241912a040804002054102c0012020820520800054c60089240020102201c0816581008c4200001100231802496a820006c0004081000090080015340d005218040142486000002200380201d0100531a4400090822008200007401c515e1264220060f8008200d86b810080da1c000c00a4801a294a0a67ddba08064210b68e1334a4000012c0665a4a2244c5889a04032f0c0fb1000c501120c04102a6010440030c4e6634922da1b0cf101a04408c3a23c480003885017c1a13028009824910cea026e230080dd0cc036610248c051290990e423c0629044321948094008804012481000802d40a300034410c0808044080046483041a80821080008500100891a86e9882640c00e4f6191208040846080104830908004321000c8186009012a1030b105604ac9b811552a40c486018080600d130f540d0b4c84a1681800044843a024080803200281208808504008c1804460402040845400c00288c019b30a02880b650864ba0080904400c8da1187d1083808f35041040a580801426b104403010004023108044088a8c084901000350648328920c0a56837808840f82400660194d462c001e0284101c9a2650798f444468c0c280e40d020a8a051121c182b5006301a110a06684c480c08bb42821117500428000800120800a0502044291500110f242c58cb58829001286c00055845218284423840058004004002048a000e0075c20320e042087d1488e5110440a12cc10a579c5000454ea08a04a140418480b0610048014044c040e001090800c0214510ae8f41250630a7804280a5210014cda4ab120002e0025184caa9029081233286000ca36c221326a24008d48c4280794241c828a301021260006200a4f6c38a8009200120108010000223084618dc0000214048442808094002811b030040090040e10a0310460002020548129000048211024008604026b0084608080414000209994b09001c0286186a81455422a24030a0c59a04412841431442914029131d4a1010862b33401000404ac04000000444080184e611b110902274d041c641002d1b00a0000011301301880a922040008212f0024940800012043c09020008401240040c140000a0408038050008911a430802923a780737c187420001c001058c0240c608a804448a48518048c38045960a1d980800401204084800465003001e00c10c910000824040482d60b04400a01000060116082080140c400313440008c2000210b44a553812220478040219728500120f10d2861483218098440f02097404812d65420868920c388000000911020000904114222b4b4091d348204282140407650494ac02a08602a482a2118080edc8e4211c1aa47023f51a021108485422800080ea14210018c1891210123000221408400001e014500c59448410693625058549014c804008e0000003321100388011220428ea24b010081123c20202981e5d48216024001b0100000008090120b02c03b42008e1a4d12f0728a3449020082800030463c88082409b019090524e4260a8e820e49651515f0504400ec132ce04520000c1070c000c0322000004010384190001b2303465087960802e88c0880ad5400da8000800000000000000000000000000000000),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x8383100885124a601949228440230704100b089708342600818100642c10e910d008e000a100002b414ccca0b50000214001c200091401a18476810816e21858028900064781080404102b9000275020808042078883d2200229980400000020199440044bc114e000320f6304000c000831bc130001ca520008a3a4244a008f100522425c510004a0a4062ba0041390030027208017518094104075a88c01200240024004803115ae02047c050c004110642211098220800c280f8d00154430100a0a189185050080c22a800820002390a90510068580228254271000108441500200281e3a815c781400400a8221d02202200af1a03080430163d401101102ec1800008921309530ca90c8491000018360248034864081918cc626040984b0049018011060a87013151008a8c80e1506088018688411d4d0a1000804002142cae2084584006080544593010168080c9a22a0106000c003002052a2281902605115281003000c485d420a4421600200400684225042ba1288133800605224021210091281800732040c0a008c44c840160006802132231005030171014b000224130783209100034a023a109a000020321524899124a84c040000590500044090d148204a148104a2c24088002908cac0ae4408801000801102275035310a24f0c108404014803004a00808420c3c904480381008b03a8881115c0d10081c0122c64086980002281a00160510000658409893c2270802820083090c100414010e443ca8018640a60a00c048480c0141940986004280b061a00094430a50c2290005860d014c408f400404140c11220c0a080800bc408902022606825003b108dc00a4160644040a8800312ba41834004800b060975230004500d10100600c8566c366a1300600808b00b150807240e9004012008025c0938042a36200025003820a64606265041c00a40004405224518c0b02400000090340c62891280160a0009c080898224419101039000506818020aa661023000804003102199541006041804544e210813060c81084722a201823180200c04024033d02f30090080c010062210804161d0822005a004410b868201084213d414080104a00120014820040a0af210140a310002109686061690840008c5028102143800421226074b819121080070a103a047c24020c4914000028923040243e20582c00008148c88382d07044c4a040000d02090d308222008290009410044410cb09044268058c04000482b504800080c68059084c82000840c2212681648443021000413200022090c20364281e0509b010c2411000040301411948013170e8c8012988280c022858105044086205400a81184088282068481041d6214006010240806002846b820811a02230080106f482104bd82004031101644849088a95028c080103140a95110921221450f31204160000780001a081233c28a14058e001885905000000a09a1180071a021808001140a52098edc6412940a20004064c17c0181054810880110812a081803e8323014d40080938402cd0087240400aca0311820007805048811a5881120a01e000418303001c0ab300100210020033540e0030309902813422580510008a01a442c81409924c81409a112c0288004500d221640a04c96060038156600200420040066a81c006060c10003c02824408d2c40890500f00020c06029a801012708059a010e48080159406260be00c082a4084400884095040c01f41930100022814a4131db8c8252814400080ca02c7000c42c82800000504d08c0038d01028a1e624082c0000f00003410246785142242484454a81460400818a054a88849091340446010020de9042097b04008062202cc0820eb10a0030081204030014235c104090b020a08810c40a8015023081105040d0820180a08ca40098b874640094c41406011000441218406c8503c0a13602184822000264100042061109340b242218108002099084d00b18080009056a090001018d00b2110486984111004148004a0802220865848205800010291910705a0e089894080001a05023e120106248a000014491820121f102e0428700084244c0e970322421000e142060a05188001084b43030b48420004628140427a828100209400240029040081415e421084020b0e8411002d0022085c341008422300401808048067a05e6012010180200c420c022a271084098306408423915100c113004154cc2046001008006204332a8200c0b050004e04044c11220c88081c800283400a448a31816048000001206818c5122501100012801c10532303132820e00520002262a100e481d200802401004b812700854680688080300642b361b35098030040458051000625748306800900160c12ea460008a81011303412801d8846e00520b032202058811e800808281822441814101001788111405830d0004a21852861148002c30680a50030c814c140180909018028328130c0089e1138401410041848608020a0087221e58c810d3000045034002c0a20000cb0813122401c0804581d444088ae0688040e0091449e182108080290060094010108418792084656057220440080040088113a81a9885a00088121a29040942902094584811000504d000010190a9244c89254260200002c802e20296000448260f0641220006940474260500462264200b000340109911880281810267000c0a448042420122503000e6408242ea1052210b001002003421128215d09580060040a544503204c0a22a50200600180030402a22c98080b404064d11500830000d10823a9a14200100800428595c4108b0c0088305438098a88045464070a8304400c04900690c810323198c4c081309600920360c00004490984a9865486424880000c1ba044044015e34061008602c7a802202205c220a80100140f1d40ae3c0a0020054110c40004721520a200d0b004504a84e200020800aa2180805050c48c2828040611540048f80a18008220c844221304410018501f18203ad4460090012001200240188ad701001480c574008272006004e41002ea3012829000451d212250047880291212e288002529c000641ec60800180010637826000394c1e9100114cc02000000100cca200225e088f02100808205720004ea0410100840f1100048a00d0c23b40840b710c2c014480031c00142000056829999416a00004280038005844b841a130040c080321608748868041070620110a2494c03292450880460e08258b036d543de7d88cc46f9ef0aadb03468),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x10dc0400294a04204142421c0a044019b0042400205a45086802140e009f21c114084264ac090882644a19104e2010044809c000814a081781d100040a2146e022000c04101ad000102d58198e00559161040800380000c1200004c69403b6302089808401320a204850488828060c2033625e400100030802694a62180906448202088094204447419430001d208a202830c15810144806080683300600940301164821284e0904040602339a042618600c10040008f224823090460049415310e10cd418350a228090410880180078012116050100311986040801c20070142184d54c4000090089e200a12196018a240a184442046c007887048610003800a3890581800c8909407a1044045600000b05111482a0209800128144c262ce2042008461223a004a1044a2390835a04005d1024040820642811540604828000490c00e02005a4644c5b02859c5004008e26c8000c980004010110d2b4d3a8a00520023110801384820005885048880448d0803a5a3a24c0a45242003000014d410008c038620830400208003a0931f48088483083e00240044a8a0882c8100db003c0c603b0a008418040100c7001c400044b621d0480800049812884410401c1605aa3401702080005510008d9000302c19ec198064000509c06645887000900010208a70b80a00706910c310040e4104010ca0a106840960a7530b00238458028028a0000002050a6c1221005d0611a01080a420042504ba0085030c923a031c00d2600396000022d001409a0520b2888d0048030ab021002a880802190800244150e0821700e581068181a1000880921440940808407182800a0c3424a91810204080811361e81040ae102218184c900226a001161804d400c262482240400a1910640840488b29e02148000c24014500508918107642f044800024184460408803ac8602344c08802c10e30122e0022831c080020942d000400c18108901a2920420560110c634a1040290133022082090203448a2164414cb005a3052420920061788c0e8901200000e100730400d100007102442028411ca8a030000d2419014a413140a650010890004c341024600184d1c248211102061028513006ca0410683523149805200a00581060212010011088720409918480102e2b1049105819294382104411208185201041360a0880034224008a9200298b9112f0a04084020714015008808883a1340200980149520209007514232000588030b1008e44983240882012300000410408601061908bc0479080ab641a0126202010527841221e04046206108050c22402424a2149498083066800180120c41852d210160178001c428e8c402a00002441280b06842120050a360008120008219c48cf504000240242013a9927024012530a00226180094054018016e028048c0814101bc816aa980209200088f4621181182200c84008104a008288ac101081d442105b520300a046440101226182a0a220b60c01212c0c10243180c0225504634624041208128400105cc829102180212092008102525680008496142020b11c9000070053090800824c5a484804040b8d02200098d090001954490ca808010024d78251e101a00c0804201a88c00300c0a102950a80422a028800580985288e4150a0308c820c02390680189100418c00a50b214492448488c0202408358004504c8401d100402408f401b1009a106000a20e8111060c5406089480ba096104038201150031e00804108001948c8c04416408413888c50c0498a188714020a8833070004252080820d043340000378948004540410e34a9400028103254700020027180282292250cc043060180004da98250231d12000108424980141a84c40004129084101831454100a0a2a1ca088532100d4040000144014991d84400d10000187508d9146810b80882282012060230d402108a01214894098384700152002048000448a61491a050010bd00301c3c510008150ac853a18d0d0081524011000208011d0900910102533454b000da1608000e0021e0400a0a1039bb0a00288042840015120a0a20101c8011800008028151c820e07422e8669088da6100a2002a400061021170240ca05004500088a685084980d0409d81c00283882070010040202e401456a02d014201543284105800c20444000592cab20c5030500100028b2c0002055c28c01c08418848c8312271218980200b8422800622a21200b9001c22ea068708548a81404008009001116100812f640002410068646842580a820648460454045106d40000c031c2612188006860e88c940610040500b20e20370000140c40283012340c0a20041100800c604ed6114118019081c00310b400416cc41c4185320a00088269470605424000210000110b58790053b30002401180011c40004ed11211202a1281429a61282020a0648a6100058001b91024488022972025350400188194000d84122200098024f114804810740424c103023a241400124221510902c229a07020082292c44d6144058e81c18310a064180000807040807440401150285c004024bd0119000642209101888109221206572003984010404140b046204b2b392a00081224423000048442a8050a410a3502485f808801450b8004010320c8808a5e0882000c0059086514082009e0200e05d8406080984a0000a20b01c311980108a00ca068022a098120a2304999002428250a50d0321402a01000912a0510180434088103381d609d0283602081954401002044040ee011140a5001194942102542181408206088024911022021581205408da40a1237406208200100a0300348028580582584c022d0884928a0600ccac02c04000544090920449a0e82c18510b000340021124800ac14000090108db5010d061b088030310220a0511283c01ca0440804a44048243350020500c4604c224c008100111091a1c0272801c00680260a4123a520306000d0260d04490b02000d861068322ca180000000690117831cb4800409428500004600404061aa3180cbc21000161401104ac18cc24a0448002700340594dc00839245016108000a080c1081002088312ece11405401009a0a119018a019000005405ad000511944201200a2021b646224020400c91ac0302802217821c140a40e400300200038115000d59000e8a463109130b4248c2d410010240810d100301002bc181050046b09050c206040124001c4e925036a2001318920204285408890a102d10c00842008452242112b04d3aa0c0000a904220b2804548ae0640082005081004d0ca8013001028e0b000461304488002b008171c0361004b43021903080820d31c08c021a600800000000000000000000000000000000000),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x3242802321180400004644018d4a5300818ca1a067804c42400501014268214d90060c02044a241412200630d00e00356043222508421003002d700fa04100040e0001102215032542160214221040a400e04203b03890c01940a09a2020012525e025a0016038200580708092620a00804c0c81101008840b631210b30c20682320290144841823105402645c080103005905700080900281391ac000160408064440e0a601722c005389020c08c024424e05a708088001488242848e22834000a8001e080213b26580108010420424398503c91020c84b0000710498841010020c480082f0f2842042072a0c21201a022024a94138220080080802488061981c450c30654000c8202216801482850011560841111e03a460000802200e05606164400218003466cd848282e05c190420002800d00d9406a260228084509050a1518233300240388004454c6020017a1a8803302c012882280fc990020000604000b394392040401316889403006a1300c20000005110370a2e0305008844348100048541800e01a0d02a548305000421210960340686c001417082010a483212209006027a010002869908931400801a08a08240270152400c0ac35544004801240089b04404a08285282a40097840886105a8a28004100240300828015009e2252d6830ea8ac86a8002d86040082280100e40880203291402110801621640810284523d021100c09044114008010131d4040d104410166664049880a30f418e000420400be32b004c0f000200003010030419452a0e0514420b021821a4820805048141b92208605008682c22214000805d80003200680a08c9014a812a4023406f0022034090402800841402a940008925060d29d26c043000083c200a040348a4978a1000e684104900862b00088692c822000110052423200b48864465000d02e858004082058f080120501003968004800200505062211866129e1128248d0904b032048800340b5808000074cae1a009009016418a1110008041c914742117804a10080600181140209801109c3c80b4101017102221908b8232f00050c202c00346899042100200c01410a040816f0851048189136170504040090081fb1824261000400400b4c4830411141500300008a0225252683092021034152900262b00200a20d6142410086404a0a44943000209281a44182a07491404c04224b02402680820901d0011285800250298bb40820c0068000464815500a21040a4842c0100160d006a62020cb4890082848c05100211909044d009310a91c8800700402a4f4004900c310a90220102d4c020b02012c0012082988c0001bfca10d094020813008010914400020802924206824261c18221b065404310862000048010288e0186980012a3852336c10010200c280914844b9880942023030340808432610434843060400221d0066510813601201870800300a604e47a0400b028855101800210902212029062688a000140916160a08b483f08a1240112004026c20800200e1301191912d040e101082880a0002540272b090590022281434e1010100440410f38224018b52240800c07624500d1080380150809000802419c8b8c02a0250804a002c585609221441262414002280401c11047202188a200220a281ea0231008a4b23080011141182a04014ac7020141a8c280026830c1215a540850206490180400d141080200a2600c940582244c0220f8422c0105400542860a00170d22008404570112034144c0820141408004948d4811188029450231100950522402060044403f020088c50049e10101020e72a08b18a42325c220002540108034524b00003418692068c22015b2409800ca408804050001608510811000824084d02e105455440890911500862000914518a12e6088160083400d054011440150580160803408833a428c51448002308054448488115515043a0590812080044084508340005010088129800c8126d402218b024b0c16000069251600840152000221d262128c6882a73820404043c900518880207e011100302012250548044620514a008c4409589490008141402081914160244075101080225874002830a1500150401a210f8220191220d014980322802008414580100c0493020508152d4241860b2000a18ac1402071a940102a0c4144400086269288046202bc0a2822002288c202710441c0100a20014123241142248350d1a00290085202a018e89cc120080048085400e008458051237018008122568c01220e78410110040404396140a22004d0486a7201520002808a0840438105a44c4c40643802000821b2010024401242887e096882834344814000288b2304a0242204842000c045508a0680102f139032806000870c0240364084533005c22001030610961043261080816060620214808ce91094480a1802040041b66250e2a4000cb0c0388a0400900002308461015306c220c1c32120b02124a0082000114484008064082014858429fec000188ca0824001a40206820195a0402204a84618049001792a0100700089c4a8464805910484c42004501890a08048969820232b00583400401a10928104228055409310000b001820816e8ca052000d0a44005c0482080b201206922101901449702a0c112c0a4820006149128290130804121435822802006a32004a5416042024860b252522028800060054144410609196801001000432120c6fc0804801010507436448c09045087b4081028414018020042104c8b16001a021850007a620e884c2220474040416809e1c84400c8201440c003008042900f442171449c10080044428c13404804802c3a9970000080d68160008902606904858920a443ca4330c422305050020009000b4e0040502400878d02081000d0ba058005311308968026212500440002209a4b088006a3080490410b3800428f49289601028021e080006101b25ca5830524880014aa01410800a0104816022007b0162012a40a9404988280b00260000dd00800142221a0b08050308224ec1409050082092c20c2068211450382a514c10600406000020007819006a63e80102100038c17862808c90133334041104581015c640400801441104818044205e2510a04081342340084420144a60200881380400a20801030da000ab09a8ab860b5a5223c805400a08060120041000a28ad04308810f48012a0a50a082901106c88012400900115561a81801254072012082882c00801464884cb0a000402f2030048224260928402087414001b0b0160348424210005060952a0582c03800c1509000409611088050603a287604450000002180642b00601488b4640101024e14e680010300002004c9f80a208a401a066008ac2f400203195110008e0120066620c5428504851080a20322b014d805800a0002104c1d03a0a090d9b316000c20011343035038022008000312e03c44410835440050a09400b42202098001530618511c0cc300892008080080220e414a9202202c0242182a70210210a787a0800918200404108c904700006909820449e050ce12102104008400d326e420083c000a800160a23890a120894000880872d03921120188182048e5001a274032838111300810340001ac4e40a004808007504d006040081d13201504620c1091404a02620b02186684246368108804044098190080282324808700d0020e034002d203d2524002022c82814c01848e06e02103801281042214203421526054220440003810004102f8075a00600421085222610356003805863002241412291020183004d9420b2140405001211900f302c298c080652958c011310000100c426200a12600000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-1359) 11360 2232 53568 256 classes (23,36) 1116 1115 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11441Form71

namespace FusedCofactor11441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2868105863) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11441^2) : False := by
  apply PowerfulCofactorCharts.exclude 11441 2868105863 107 [(-10191,5200),(-1359,11360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor11441Form25.verified
  · exact FusedCofactor11441Form71.verified
end FusedCofactor11441

namespace FusedCofactor11489Form55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2860111833 (-5439) 10120 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 2860111833 2230 53520 (-5439) 10120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5439) 10120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,6,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5439) 10120 2230 53520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11489Form55

namespace FusedCofactor11489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2860111833) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11489^2) : False := by
  apply PowerfulCofactorCharts.exclude 11489 2860111833 108 [(-5439,10120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11489Form55.verified
end FusedCofactor11489

namespace FusedCofactor11497Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2858784904 (-8905) 7272 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 2858784904 2228 53472 (-8905) 7272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8905) 7272 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8905) 7272 2228 53472 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11497Form36

namespace FusedCofactor11497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2858784904) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11497^2) : False := by
  apply PowerfulCofactorCharts.exclude 11497 2858784904 108 [(-8905,7272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11497Form36.verified
end FusedCofactor11497

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table11265 : choices 1408 32 [11273,11321,11329,11353,11369,11393,11441,11489,11497] #[3,0,29,3,11,5,3,0,0,3,5,0,3,0,31,3,0,13,3,7,5,3,0,107,3,5,7,3,0,0,3,29] := by unfold choices; decide +kernel
theorem exclude11265to11521 {b k x y : ℕ} (lo : 11265≤k) (hi : k<11521) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table11265 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor11273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2896530882^3*11273^2).trans z)) limit
  · apply FusedCofactor11321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2888337736^3*11321^2).trans z)) limit
  · apply FusedCofactor11329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2886977838^3*11329^2).trans z)) limit
  · apply FusedCofactor11353.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11353^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2882907730^3*11353^2).trans z)) limit
  · apply FusedCofactor11369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2880202282^3*11369^2).trans z)) limit
  · apply FusedCofactor11393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2876155988^3*11393^2).trans z)) limit
  · apply FusedCofactor11441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2868105864^3*11441^2).trans z)) limit
  · apply FusedCofactor11489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2860111834^3*11489^2).trans z)) limit
  · apply FusedCofactor11497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2858784905^3*11497^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor11521Form39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2854813334 (-8479) 7800 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 2854813334 2228 53472 (-8479) 7800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8479) 7800 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,7,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8479) 7800 2228 53472 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11521Form39

namespace FusedCofactor11521Form60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2854813334 (-4321) 10680 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 2854813334 2228 53472 (-4321) 10680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4321) 10680 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,6,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,6,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4321) 10680 2228 53472 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11521Form60

namespace FusedCofactor11521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2854813334) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11521^2) : False := by
  apply PowerfulCofactorCharts.exclude 11521 2854813334 108 [(-8479,7800),(-4321,10680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor11521Form39.verified
  · exact FusedCofactor11521Form60.verified
end FusedCofactor11521

namespace FusedCofactor11593Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2842980912 (-11305) 2568 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 2842980912 2222 53328 (-11305) 2568 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11305) 2568 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11305) 2568 2222 53328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11593Form12

namespace FusedCofactor11593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2842980912) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11593^2) : False := by
  apply PowerfulCofactorCharts.exclude 11593 2842980912 108 [(-11305,2568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11593Form12.verified
end FusedCofactor11593

namespace FusedCofactor11617Form49
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2839063948 (-6815) 9408 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 2839063948 2222 53328 (-6815) 9408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6815) 9408 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x4808481004394808b0d4c900609000142680c10280062210a128060001c0144c048a0425032320389c00241010050cb00d20800c8380a1099448010208116000885a1001e284c8221054042180403931d000880c1010006bd892282380a1100844c0300300d3a8001002315054424009080104c03a28840c30210340410d90a1199284000052009464002814c00ac060301084123104880041120a2e74040400140005010046018d34a75421088930090060034016281024001849840921a0018808ac01068200801208c40c08d00348420223002220710202052135840089e8229410380130430c48051581c0402460498405a0080840cf034d03a89e0004042000120000a12282c91022a52860b80010166805000a8a623204605d0800838adc0068080060b059a30084804001048d04426c6880010044820760a4941220882274600581441481182281003241440044249004254208414043e000002e830223a010221c121108808019431402154166e10044010a40407908210058410a9e000450c81120000a51b01900a0c1041431940b44042020562a92031045008630ac020410012051341084b9022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6815) 9408 2222 53328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11617Form49

namespace FusedCofactor11617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2839063948) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11617^2) : False := by
  apply PowerfulCofactorCharts.exclude 11617 2839063948 108 [(-6815,9408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11617Form49.verified
end FusedCofactor11617

namespace FusedCofactor11633Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2836460123 (-9585) 6592 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 2836460123 2220 53280 (-9585) 6592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9585) 6592 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xfb0d381580440022000c4080211204b59219820b410085b55989100005800c621c81b1c60aa02840050200026a02062c39a202816009a002804000c2f199416050081201002606200200002d1201100104b00941309851cc1602020086800080080a10808401886400db035204898184809c11a93218c100f48ac054542a208000028a0200480482a2e0465eea20082641dc820ee20e12000e9809087160aa8446810008000c80c84449050580000043000633562201029c80148802c5b34470b50c282498a520130145c8064a4980a1c59600083278300c02400302400481a044020480002810d94800000000804000408a518000e054000241814382b12600a1c4219c04c903919402412114402020005840810040840150480001080a41001001044208409811850523544a3410800300480388000045060000d9000880842084082114c8500848a0ec520b18501ad68030080010044800664181f22442a00d84950a42f03ca00088d8012e00000004a705111145302450110c40420100050520432d914c10828a008002204100183420080040c808006380060801000543160145f60821040a1400a005d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9585) 6592 2220 53280 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11633Form32

namespace FusedCofactor11633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2836460123) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11633^2) : False := by
  apply PowerfulCofactorCharts.exclude 11633 2836460123 108 [(-9585,6592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11633Form32.verified
end FusedCofactor11633

namespace FusedCofactor11657Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2832565557 (-9975) 6032 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 2832565557 2218 53232 (-9975) 6032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9975) 6032 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9975) 6032 2218 53232 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11657Form29

namespace FusedCofactor11657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2832565557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11657^2) : False := by
  apply PowerfulCofactorCharts.exclude 11657 2832565557 108 [(-9975,6032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11657Form29.verified
end FusedCofactor11657

namespace FusedCofactor11681Form41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2828684333 (-8319) 8200 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 2828684333 2218 53232 (-8319) 8200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8319) 8200 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,6,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x100aa26e0012048c50428003326181542612421828809180008208b0d8b79061582081408a420530004c480ce151c12c001103c12085c3244005024470e008c04898160430c150408c5007219280e14000850129448018251706404cc8c42080380284a500100d81f110040c818305220730842462822a0010051339a28500880000f11bb0406c13e200d01011180d28802170c2055610036d0001e442215c12280068028a8a4242a81000c814620063251108809a0a828644c5024dc3000c2080c01c95a0248430010923a2c911422102801a101d78680808f0819420210e6900460000564a9a40009820830141490081252818020004d00f8c26630330c41a00111ce1022111408612084410502615a801952026024009c11221681c0120065022884302081d02400a0d4835012e970402089868002494037100402428844d1180d06000016e9003521110490252040813a1a8a8281419202c2081a10a0a004f02a488591027001854f0c0140556000126884a2802885815000c61984188040904180d840b11c140048268272482000a44a1829380d110082282a0580d4d2404c64000144aa060112500265d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8319) 8200 2218 53232 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11681Form41

namespace FusedCofactor11681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2828684333) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11681^2) : False := by
  apply PowerfulCofactorCharts.exclude 11681 2828684333 109 [(-8319,8200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11681Form41.verified
end FusedCofactor11681

namespace FusedCofactor11689Form5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2827393544 (-11639) 1080 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2827393544 2216 53184 (-11639) 1080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11639) 1080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,6,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x1221e21390910062380425900806480d24085408c028400a0420ccf800e291c310183000040006808c029b04085b00800d156008c806154005805c06028019026189021910a44280004818c00a8a802019c2900f248400016400810500425ac40c80142000150da024ec08a0100621036a2a10440028320314243a011002414208058255a58262500400a0008621998005499048d04007104530400a81801a391a621900b24000810000024210ee0a21214008e9420c423d80160902086200445342012048d820e09828a021225454304008c594010a0388010c021222200414001816600c042427008911a20c0200107300050911050824024400010640970d2a88121136480c2200081405888498820890024ba008200101058842030c8243c81480048100a44a085020b510082400408206546050a20414062220884058c10240404a23653284001080a48481608043072cf088000290800c6c11c01510400940152904e05420090480818600c81000ee8282900c420020141f0030228012c194022610d0183048400a15041000854060f2080d851800502020207520c061a82008041206a001621085d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11639) 1080 2216 53184 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11689Form5

namespace FusedCofactor11689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2827393544) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11689^2) : False := by
  apply PowerfulCofactorCharts.exclude 11689 2827393544 109 [(-11639,1080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11689Form5.verified
end FusedCofactor11689

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table11521 : choices 1440 32 [11521,11593,11617,11633,11657,11681,11689] #[0,3,83,5,3,11,23,3,5,0,3,13,0,3,0,7,3,0,5,3,0,0,3,5,13,3,37,11,3,7,19,3] := by unfold choices; decide +kernel
theorem exclude11521to11777 {b k x y : ℕ} (lo : 11521≤k) (hi : k<11777) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table11521 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor11521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2854813335^3*11521^2).trans z)) limit
  · apply FusedCofactor11593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2842980913^3*11593^2).trans z)) limit
  · apply FusedCofactor11617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2839063949^3*11617^2).trans z)) limit
  · apply FusedCofactor11633.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11633^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2836460124^3*11633^2).trans z)) limit
  · apply FusedCofactor11657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2832565558^3*11657^2).trans z)) limit
  · apply FusedCofactor11681.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11681^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2828684334^3*11681^2).trans z)) limit
  · apply FusedCofactor11689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2827393545^3*11689^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor11777Form31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2813291394 (-9855) 6448 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 2813291394 2212 53088 (-9855) 6448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9855) 6448 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,6,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x52462e84ad9139c119841d29440e534cd540c0e4c5cd898070d2bf81f2215062e59c1078b4cc103483b317060e46a1751fa0420064101a63016ca94e21407c4b41dd58c0cb7205068912821716213665824aa4807b344324fb404343d26d94575d00482ac3b1a392d0a0e7c02cec10ab489d3157980a0081f5f90c00f8069929a4601353201b9623924e6e812728c3384ac32828c7399e2446a69a4111691c101aadc28841a785b013cd4a1a20e81a33804103bb84e841537948c4c26d41246001022e9a339e555688094b6c2dc04c0c052a88f8c4c81435042ae407ca2298d94284061677343010a14d8ca229f013aa10561409918f88aa50181901da1b694808b5553ce62cba20400312415b2191894f65410b90eee04100e62c0b822c2959e406d0f2c108a1daac041c4b44412cb2b1123cce718a0a61a90e618a7240bb3924e234ec0265640312ca4cb00f80184fd7c080280cf5465c896a841b9a01f38285a4e2c6e1aa09005d7514db25e161016f9261166f0092a920d33642347420a448b0502769818d5dc1691f0142394a9b40632c0413002102fc5742b138307466e0960419968f041cd3a3054227c0fea58700c8d9d193818155996538114a5c10cc41ce44da90ba31250000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x12900224e6120095180194599608000080c10184c24104a1001144b012c30e008aa002100300c205841341b08844840307d28142100801b054084100080c8029900909a815d2000a0ad0a9814d080a051d085241006205310031830011000a41880040851e070442005805001560073b004989124a05a1b0140840898c900461012c65a0b81111b414047410481c11110448260110009484521c04a42dc6020440020498020162468201d145400a15c9100403a1b10260b864f00edc00a180021202e2231a112c609013093a335088040061240831462aa08066706180a600008101104505608012404142418001f02e39812088394010c08060810d260841010212101104248a448060122037012a011821165030640002006e0026428346100a98058b20ac14a02025072551404209380a1c580471064040601c06204029008834d617080a0c430344f1c300041a022204010320150a270319099a00000040ea52210c4020001010002a0805d8005c02101413800e07800040003512220005151b0024c22048136b1280a108020208c222a00a088c13799800ca28382008280a000a8a08434800420a08904844019102024342002048003224039a684fa0908a000b409049832ae0429450209ca0ce0024215108428214200a3004802c40029000c050829581cc98081441a9128321503a082512158104014300d8201201421103111261d801b510585101105008016620414c07908a050f43260c00009244b0401250400000d6d080000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9855) 6448 2212 53088 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11777Form31

namespace FusedCofactor11777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2813291394) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11777^2) : False := by
  apply PowerfulCofactorCharts.exclude 11777 2813291394 109 [(-9855,6448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11777Form31.verified
end FusedCofactor11777

namespace FusedCofactor11801Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2809475791 (-8601) 8080 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 2809475791 2210 53040 (-8601) 8080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8601) 8080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8601) 8080 2210 53040 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11801Form40

namespace FusedCofactor11801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2809475791) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11801^2) : False := by
  apply PowerfulCofactorCharts.exclude 11801 2809475791 109 [(-8601,8080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11801Form40.verified
end FusedCofactor11801

namespace FusedCofactor11833Form13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2804408392 (-11495) 2808 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2804408392 2208 52992 (-11495) 2808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11495) 2808 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,6,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x64401050019101122ab04061008c68cc8460c4000040201120900014e0801052061400b04010280882bc21b880082c2c0004d0281ec1022581230224240360230040111248708016a0984170801a0a0ac700851089300108847d008140ac804ec5110015903910c0000a7400871000a10a22000812854d801100000a411010310048e784980094c05804600482862c001020881200141b060000a0580e0020481600208301ea0b80831a0040724e66090221030880051411068088010803320240c86401804400200a28a000090a9150642a0080001014378831080c06802021a90130b67142048671110917820400839dd012405a08315824035c848121100428208001007008c5880a028c81598018a50491224470ca20a1d00c9a61010192d20a10009a852651420010681840082424c1c21d01884029083455a20d84425a022050733c4036c204000000a840518140400204aca00c42a988108420c4030802185200699001022011b4020126885119840ac32100004006100019517056b402501004141601381248103018958a1281c444604b172794601430001330012020b01050250203e8a048901800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11495) 2808 2208 52992 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11833Form13

namespace FusedCofactor11833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2804408392) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11833^2) : False := by
  apply PowerfulCofactorCharts.exclude 11833 2804408392 109 [(-11495,2808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11833Form13.verified
end FusedCofactor11833

namespace FusedCofactor11849Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2801883248 (-11049) 4280 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 2801883248 2206 52944 (-11049) 4280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11049) 4280 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,6,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x41082050a005002000a862c028bec4040031c0030400003068401000818414500400110208a0a40865b2298228088620210080094e0a22228a604846c0097000000012a1485e07940010c0f912215006c2100020089000cc9058c280d6b40182990a0109141d8a0440421042041080008a0c0001b20084001802401c400230a0a46a8946800800822104204ca090000210148202c20408020420084824228804040010ce026481c8ca028705624c014388000702a000120c0010080008114a3014086ca40000000903408804090001806012001812001438b2c001064f0980a2e4032524c16a185049314a4000a440162d9a2380c66ac4402053948282c0000021800010001901908888438b0554223409dc41c24001d3017510041320ee410090090545c08cbd5104000014501018201e91580a8a80c2404e08d4990cc801b606a409130040508404200c42c0404010d000105804a0984c28e600005a240220020890080130310010185e33282c0a0100b004d001402000d4040c587344051501420028100010018c43903638c142daacc4880002c96b243304168201100062040108901f61a702b0088005d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11049) 4280 2206 52944 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11849Form20

namespace FusedCofactor11849Form43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2801883248 (-8151) 8600 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 2801883248 2206 52944 (-8151) 8600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8151) 8600 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,6,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0xc0002805000800de412801201024900106408000820000003054080800008a000008400010464524806211180c03020431b8119180d40d6c420420120808004210000480086030c46c90490029402d0498007300882080000409000401002902000804000020e0800002020020840408010008810000808180003290ef2940040044c0448d101894202100004900005000401042400002088401f80641ec00040400a010500000679131180022220106e10c00142610c008010280200500318882de0001580028001030280000132113c402289041408204b81891c088046801c889448948914889c00b100881c48c0e90208141048a2011e4426400000a0604000a000d40003da088c600500200a0400801843214001843b0402222000c4644f30000050402801010001bc1300fc01088200001210401000500004900004202148c04589101910010014a7b84a60000c08080004088004008101082002020000083820000100800204a004010004810000082088067000c905a014a0049049b118603080090000421000808240210211b581580c4c40ec6102060180c4423009251310400010800002880000808150600000020800081304004920402400a413d800800500a000180000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8151) 8600 2206 52944 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11849Form43

namespace FusedCofactor11849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2801883248) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11849^2) : False := by
  apply PowerfulCofactorCharts.exclude 11849 2801883248 109 [(-11049,4280),(-8151,8600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor11849Form20.verified
  · exact FusedCofactor11849Form43.verified
end FusedCofactor11849

namespace FusedCofactor11897Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2794341796 (-11865) 872 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 2794341796 2204 52896 (-11865) 872 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11865) 872 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,6,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x90289a08425c82010c61580408200102b15490188220828632816880840528d80c805060bc0008a190224003c8410802c20854dc200880214808000ca18a010aa0b0204438242211010000017418111d0084a8410828087c1920a200221248028829023045020091044113a3002c20089040ec14928246822136344000b346010900800256e0034040030586408c0ba10010700b34028005453120454a50c1700020900005091416487513c000808400100404206781a683808048c093080b098218624028ac00113d045282070038810102909ac20690840446004444009046206046803101158020d040000c24c20490d000c006802c5020483aa1084449804800a02008c031a695173a0202000a002462091000822416005603018084200a40128c80050286c8508cc942000108186042068082004840082601d1400200462a0a8848226018018069d431245047014220100440608080035e8084300807263a0800f1426411082a041022c00110b4641c05084ca2400200a19601a4100191901c4e0012080028980914084a011085094030000e0284d018205000c4586a64803048009010902008729022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11865) 872 2204 52896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11897Form4

namespace FusedCofactor11897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2794341796) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11897^2) : False := by
  apply PowerfulCofactorCharts.exclude 11897 2794341796 110 [(-11865,872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11897Form4.verified
end FusedCofactor11897

namespace FusedCofactor11953Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2785607275 (-11375) 3672 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2785607275 2200 52800 (-11375) 3672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11375) 3672 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,6,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,6,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x10180c107904890c0544295809400010108812a4d00ad164cc2043180062160800143894b84451086194004012b91411000810b54c0000818509485914008051862b0600413006249104038001540a09030485048060256a429800c0001016e8020a0822224802500814588a268491408905508364112007706284484244006405190182061b0430000481a6b24201257620041a88a09e0108345052201b00235a8088b100810f00020a4403c041098003042580351d20200f1005350608000f93130030e2c009181a101138270a0242592118a0c0885c880400464015062480400c6084802146130060c0020008a9e200025040d01100a07400480020c9a2318041b1506120e70100471390020800dc0020320140b0820810201612092080a4124c028c0043040002c880a11a1275008c00420e01462048220802214b000200151c2a080c32980310185444701208038009d85a0500601011230a472830a0070140700a8822480f9026241008081158a000a401414b07903212a9326020000038884042382098c04a0802948852011044012319000a0004900420d2168812094820520ab4011180003070b8000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11375) 3672 2200 52800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11953Form17

namespace FusedCofactor11953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2785607275) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11953^2) : False := by
  apply PowerfulCofactorCharts.exclude 11953 2785607275 110 [(-11375,3672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11953Form17.verified
end FusedCofactor11953

namespace FusedCofactor11969Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2783124213 (-3519) 11440 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 2783124213 2200 52800 (-3519) 11440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3519) 11440 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,6,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3519) 11440 2200 52800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor11969Form65

namespace FusedCofactor11969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2783124213) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11969^2) : False := by
  apply PowerfulCofactorCharts.exclude 11969 2783124213 110 [(-3519,11440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor11969Form65.verified
end FusedCofactor11969

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table11777 : choices 1472 32 [11777,11801,11833,11849,11897,11953,11969] #[0,5,3,0,7,3,5,0,3,0,71,3,31,109,3,0,5,3,7,79,3,5,0,3,0,7,3,67,11,3,61,5] := by unfold choices; decide +kernel
theorem exclude11777to12033 {b k x y : ℕ} (lo : 11777≤k) (hi : k<12033) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table11777 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor11777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2813291395^3*11777^2).trans z)) limit
  · apply FusedCofactor11801.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11801^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2809475792^3*11801^2).trans z)) limit
  · apply FusedCofactor11833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2804408393^3*11833^2).trans z)) limit
  · apply FusedCofactor11849.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11849^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2801883249^3*11849^2).trans z)) limit
  · apply FusedCofactor11897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2794341797^3*11897^2).trans z)) limit
  · apply FusedCofactor11953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2785607276^3*11953^2).trans z)) limit
  · apply FusedCofactor11969.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (11969^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2783124214^3*11969^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor12041Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2772018537 (-9591) 7280 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 2772018537 2194 52656 (-9591) 7280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9591) 7280 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,6,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9591) 7280 2194 52656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12041Form35

namespace FusedCofactor12041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2772018537) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12041^2) : False := by
  apply PowerfulCofactorCharts.exclude 12041 2772018537 110 [(-9591,7280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12041Form35.verified
end FusedCofactor12041

namespace FusedCofactor12049Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2770791403 (-10001) 6720 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 2770791403 2194 52656 (-10001) 6720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10001) 6720 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10001) 6720 2194 52656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12049Form32

namespace FusedCofactor12049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2770791403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12049^2) : False := by
  apply PowerfulCofactorCharts.exclude 12049 2770791403 110 [(-10001,6720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12049Form32.verified
end FusedCofactor12049

namespace FusedCofactor12073Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2767118135 (-1705) 11952 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 2767118135 2192 52608 (-1705) 11952 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1705) 11952 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1705) 11952 2192 52608 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12073Form72

namespace FusedCofactor12073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2767118135) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12073^2) : False := by
  apply PowerfulCofactorCharts.exclude 12073 2767118135 110 [(-1705,11952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12073Form72.verified
end FusedCofactor12073

namespace FusedCofactor12097Form71
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2763457017 (-2015) 11928 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2763457017 2192 52608 (-2015) 11928 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2015) 11928 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2015) 11928 2192 52608 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12097Form71

namespace FusedCofactor12097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2763457017) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12097^2) : False := by
  apply PowerfulCofactorCharts.exclude 12097 2763457017 110 [(-2015,11928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12097Form71.verified
end FusedCofactor12097

namespace FusedCofactor12113Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2761022990 (-6705) 10088 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 2761022990 2190 52560 (-6705) 10088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6705) 10088 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,6,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6705) 10088 2190 52560 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12113Form52

namespace FusedCofactor12113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2761022990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12113^2) : False := by
  apply PowerfulCofactorCharts.exclude 12113 2761022990 111 [(-6705,10088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12113Form52.verified
end FusedCofactor12113

namespace FusedCofactor12161Form56
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2753752950 (-5889) 10640 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 2753752950 2188 52512 (-5889) 10640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5889) 10640 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5889) 10640 2188 52512 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12161Form56

namespace FusedCofactor12161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2753752950) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12161^2) : False := by
  apply PowerfulCofactorCharts.exclude 12161 2753752950 111 [(-5889,10640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12161Form56.verified
end FusedCofactor12161

namespace FusedCofactor12193Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2748932770 (-11135) 4968 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2748932770 2186 52464 (-11135) 4968 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11135) 4968 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,6,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,6,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11135) 4968 2186 52464 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12193Form23

namespace FusedCofactor12193Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2748932770 (-2945) 11832 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 2748932770 2186 52464 (-2945) 11832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2945) 11832 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2945) 11832 2186 52464 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12193Form68

namespace FusedCofactor12193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2748932770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12193^2) : False := by
  apply PowerfulCofactorCharts.exclude 12193 2748932770 111 [(-11135,4968),(-2945,11832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor12193Form23.verified
  · exact FusedCofactor12193Form68.verified
end FusedCofactor12193

namespace FusedCofactor12241Form55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2741741900 (-6191) 10560 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 2741741900 2182 52368 (-6191) 10560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6191) 10560 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1c0010115295484e020106621092381650c108a08151935b4024040a406a549c00e01c0608c80a442e006481843028c2320801b5120c20007aa00c8818485515046c052a2010a9182820280a4822bc8040008f071209072082324c201129001285c02859800051200411762012c09b02114101923d25200211e0a8082d7722141a42084c00128a180c16a02078032101447089b3e000d004c8e61050903d21a3054009045029300c04940830080002f498c2a778900c00088f401081260952c48230833a90860a15c0049b202682128f1d1038830000c180a38c10a80090d302640001510a0001c45426043518820401430c960048ce281280011404181582b542481812e0624918084a04006104482accac010c800219d204409008840e461825205018740090911128e1205222440061b50d0040a208280401c88eb0041c16c440049010268b4044081483c6128402a709043d4e010924e00040002c98403911c46d4800a1506b1104112302a0a024c109a400219c513418005184160160384a1223401905984991c0b8005040150f809208060084448383110a08a01830083222088375a42a0224442900000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6191) 10560 2182 52368 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12241Form55

namespace FusedCofactor12241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2741741900) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12241^2) : False := by
  apply PowerfulCofactorCharts.exclude 12241 2741741900 111 [(-6191,10560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12241Form55.verified
end FusedCofactor12241

namespace FusedCofactor12281Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2735785311 (-11481) 4360 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 2735785311 2180 52320 (-11481) 4360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11481) 4360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11481) 4360 2180 52320 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12281Form20

namespace FusedCofactor12281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2735785311) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12281^2) : False := by
  apply PowerfulCofactorCharts.exclude 12281 2735785311 111 [(-11481,4360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12281Form20.verified
end FusedCofactor12281

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table12033 : choices 1504 32 [12041,12049,12073,12097,12113,12161,12193,12241,12281] #[3,0,0,3,5,0,3,7,0,3,0,23,3,53,5,3,0,43,3,5,0,3,29,19,3,13,0,3,7,5,3,0] := by unfold choices; decide +kernel
theorem exclude12033to12289 {b k x y : ℕ} (lo : 12033≤k) (hi : k<12289) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table12033 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor12041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2772018538^3*12041^2).trans z)) limit
  · apply FusedCofactor12049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2770791404^3*12049^2).trans z)) limit
  · apply FusedCofactor12073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2767118136^3*12073^2).trans z)) limit
  · apply FusedCofactor12097.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12097^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2763457018^3*12097^2).trans z)) limit
  · apply FusedCofactor12113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2761022991^3*12113^2).trans z)) limit
  · apply FusedCofactor12161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2753752951^3*12161^2).trans z)) limit
  · apply FusedCofactor12193.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12193^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2748932771^3*12193^2).trans z)) limit
  · apply FusedCofactor12241.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12241^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2741741901^3*12241^2).trans z)) limit
  · apply FusedCofactor12281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2735785312^3*12281^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor12289Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2734597872 (-11039) 5400 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 2734597872 2180 52320 (-11039) 5400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11039) 5400 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11039) 5400 2180 52320 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12289Form25

namespace FusedCofactor12289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2734597872) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12289^2) : False := by
  apply PowerfulCofactorCharts.exclude 12289 2734597872 111 [(-11039,5400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12289Form25.verified
end FusedCofactor12289

namespace FusedCofactor12329Form77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2728679947 (-471) 12320 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 2728679947 2178 52272 (-471) 12320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-471) 12320 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,6,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,6,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-471) 12320 2178 52272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12329Form77

namespace FusedCofactor12329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2728679947) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12329^2) : False := by
  apply PowerfulCofactorCharts.exclude 12329 2728679947 112 [(-471,12320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12329Form77.verified
end FusedCofactor12329

namespace FusedCofactor12377Form64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2721620539 (-4185) 11648 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 2721620539 2174 52176 (-4185) 11648 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4185) 11648 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,6,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4185) 11648 2174 52176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12377Form64

namespace FusedCofactor12377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2721620539) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12377^2) : False := by
  apply PowerfulCofactorCharts.exclude 12377 2721620539 112 [(-4185,11648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12377Form64.verified
end FusedCofactor12377

namespace FusedCofactor12401Form49
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2718107920 (-7599) 9800 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 2718107920 2174 52176 (-7599) 9800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7599) 9800 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,6,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,6,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x14441484013c429c664200041a8101004502849104980500010929608766490260020282008428210aa001831a04089ea860380c743020640000041401000852000a82c0101514692e0300ffc50180d1e0c094029102c24b01000002404c001810004b4090100809c08204053000490d60835824923930b521112341202b7403e01418c909902009310c404267519d42980020448c010000b49722402861643004242030b40008502070380f220181ae6a70c52280a162101a44061181e2158c452c808730444c152635e88a540a1500848404c54715c414046496200c01040122880800448851000193018424b710e11cc0006002813a000044448004020000784c2130406125200000a0230b0b4232b4b0c02006100e82000251018001120a0d5608291f1c2a48040d4c222aa29890049314629492603408401200430302c0871960904b22817dd7020105c808202003d260006000900840822880803418021208502288214100080100c10800a09a1034c1040144001210210845a4004c00002091402258003901ff220201089120420c0fa910139000b8820c402027021160008428c00888100001922400038608aa00500024001401150160a0080042040a8cbdba8a8100a4589caa5809028c684bc43001a62100c8880600c4088001408160108a0043051500e085124c30fa4924910448703922430010104320440a2044c44060c23611be702100020006010c89f50324420c085120a12a4990212b831400070023a110480200000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0xa0214490f092284052c420860330184108d230a88013c801150c46d010a4084094202d840e822610864417022c250044c0c880290d0390680424201609c11c51208902441228e008409c14f283902100300a5c48048e94030549005880011a0092b478243100023090789459081400028109a2c80741009e4020b804c074000e5a70002e02035819018602606b00064112940294882606826012a0c1520190517114020c3040288e800d202a64995012c000043b2050a04dc2005110c1a2001160c2228e2103210084c084711017428430850ba02184461c10008386221910136100c021b2022a480e2016680470124a4800171023a000496265110e0007088a64320a951000022a54132402811581a88140250a05134a014b228141c31402010804028c3c0234982121064b1009002900f18f0094009c408c960001a4c408d4e81a002040058172839509011220242a7018604412814822061920a0d98400866c141020280309f90c0140442200182ded06001108403340718e02cc020101818a502946060224012406b9d602480200740c2900250c0b80b4140888421110282d8120099532a6401205234160410820682c49403012b40b520300a41808e8042017101839010201a7960102026060cb0809010d30604e3040085e8400831c24018251248a4180254612e20000011d218a0504b1a10858d20a00041e912121225e080402a1006666008540350402466319890082822e0410264082074444b220244089011348c0904b084210d2090300cc2293032510cc001c0550806010aa03857005091002242803a883210921849084c11200840f1863c08401294248888011112429612a80046188005521800000000000000000),
      (73,35,5,3,0x1eb22c742790b8d135f,0x1200207040640269a104b0800030a25e2048030281a08048b808404a61348ba020008214008820528600080022a096023b00071081008262181100a00a1020203050041641211d900000940080838040171ac1010210004431227000048508801500052019ac5802101d14020021a0c0000242011822805012250804240021100600290028020861409c204c0a8a480450400001021086004838148a0104c00009a80b229153a31020520800082884802c083024a800004c008431200021411008884100448921000a1008bd8801c90280800f9948c500201004200001301c0411850574053001480a0020221040000605176404820b80c420841010640908003200010090248606080050200211a40880134181c018842000141025c21000c1c80191010004001442220c3004a0000086003a04098252204201014047413189120a26004368202208822020b610032282448c6417101404021022520c8102e00308000029006182221140010004044c009c1800421d204140002108c01c0c164008812c42002050008303092048040002600084813040410821180e82090137450300001042202002809400650175050c4101c064000021004020051894cf80080a049c008de880428004248910041088804414200024610801900000a9206081a00908a08000825020462e544a2680ac80001904028940e090030842040000105100928a819021c814308200a004a003004420012100852240500a20c402120000182c20020145c04200d1acc025000540088509000072246110004204041ac740100e0808014800004dc424134100506020204280280440c232080408470006e203482a200080030a50208801420800202e896432901080e890082c0a06009023d22860000869042cb20130107020024000000000000000000),
      (79,28,5,3,0x130b409e755186fd2f37,0x181a0101bc15c48588441c8a94c2009a0214d580402282010200100425c41f240464198788ca000494a98081041481e0e7110000484400c0209a80c103000402c8281104018a15fa43028321410014895e0c23501405122144841986441ea006a0b80910934e01995124a0064212800020030e23010280481210c6a8144af0289210225008080180004f044022005810860000e08468311dd449005008c6020140006083032a00240c9115c80d20605990821e075490c20005004ea6210014b621432b00174c400592248ee82a1014b0980c30d3254000b494308c341411142c66831a0812e42028000840220040cd843005423d0a4581010c809262b80523464c0150806000e10004c81040100a4041100086a8048c8055286020000600010300a040400003b402149091033302808a60d703094400d810171791a10925485040402010008400680039222000016084104902100222213080802504b0109b1f0c0205301214d221030000110020154001d9110492a720e508408890000760018008c0382228110459e8c28164040012200040108ea3a2002334184049862d040069800244082014848c94000502788718d06824c281304516857480a0842780f1a211281a3010140824032a0031080204001245c100602044008c4224000f58f9200c2880252f9c0320d08a0119290001964c099958a8502a10058c202c90e1c2c402103002807020240a12a01910040083c2000802205462d24914540023c90800100204e322010080840551221241000500042504000111b0440140082a005020c20100e040100050002e688100210801a040902082402801892610061230a052d8f8000905c108418084014008500cb909aa080f3408180248a8b80405a85703041061110c0110030081501648001603a325b806200144000008f41240c09c0124030000302042203021241828421002004082082200004e424086084bb803845020108c3c404804753871a01844d0a8104011051848401020249400c424000002a208081193082220bd3412b1202100074898288000011004a9a004040e100006cf4bf618aae7902d0c8),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x181c2801495a2454293174001027000310024284441e30103ae0d0e604432435342006097b00c25a7a0a00489a02c840003140000201000208581081805900b2600c4465515131e845c028e80002000304024090537c019122c0313402f42f524b80128065ab0438807ac2928ba720870e101043119ce691ec820001ea42200a00080190c801061320c0001142010148200000652055022020120800076128932324e0180ca8f25451c139043830a180ec4008580021910480c00120068a0200002022109248c28200000180980094402062b42c4fa8a0810a70c14080100603980020a0818329dce1c424404b021364001000c202258200085022a35b94804895ba100ee9a181082412f4925c02bd00c43c1d04d36209241240da732870495208c20e1170835c0181e28239745048a2cbc451180426ad2984006a30825826f8c745910000002012144011b048411254db9e264c0c2014010007868009045004402409400000900a20818501260641098019257b33c383508543d970443420d068d5deaa0900e4004085680d0088108000400b1a8024a29891134501627c05bd43a1cc03144c05880c8c1009c188a024600000080020220800040a4c014a4680c46a259192149188c620820c0204c0c500800422012001000087011422820400002851086002030a804ccd04c8950aa3a42928b8541a01d813811b8434141980a00044120029003c0c9c38404e1005bd20908180005402500006e00400111900861105800080900c0004090b00841a0041101080082201420414900304310010204811080840e00200044828060e0100182000c5001004a0014c18ef05415050901c29aa1680240008280d18010100544244b846a14c5582a0d00088d4500000280130441a802056c98e31b544098400c13f45b820a100fe26b8905022835794112894000106600028690098100c002080006542c4000149e810076d0188856b2027252109ab4282072616626124e0904de0e4e4811129024a24000a001802040a4c816200400000508403004144002652c041000020044048110102095006025d10caa58a20842914139090020004a00310340215c025c6d4203000b4ad52583c8607238491a041278c2020201d8420900002021044112002161046001013b24392088066217080dc0620202800a820501840000000000000000000000),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x4b603c960c0880a003408b24314522015412cd0034229007000004801192038d08090483686c84410388024662167548903102e2086802104080a5c20002a02884300110930363801000c040100018408412a16510071c1a0e98e071d080002a8802536181026f0744641a30400340a0299080c4300c86a07284c00622100231245c038000142720104505200118000080c040106940094501d00000985028c01100000c21410a08d084001a84a841b3006f059084904b0740424b00a91052372025405648928a0083149308000000b0a004071800e203851d4005468c0520069a0a41801101e24e41b10029305a62100a9624096802235201ca0800a020802082080da90102e0000101406a1a28c101140436006293c601054180a04004044024090280d8040a20142200028034880c8000e88510440012c400a10100203188120800105004402912148800c060003002180460280b0146110832344810a68280005b3a000000c1c00848c13422a04a8c5048120c32c0043360e2010000534200cc00124200488e492165c32023044424c2005081910090000581400140669063401008000a821822128140468e5084458cd800001d890a21780448d61088104c5140004006a24000808510fb02192e0850a2864150200611162404002000c0002330cb420c51258b268d245182169866200018102001012344430020541302285083a4c206f845080804122b001000145190408841589100f422848dc00000d98d1108538b10140a4220c28a8000804016304b301400140d000048044c0850021901110620261d34249388901212400198021650000402303661001a61824090518a942a21641890801c18000000e6d0000a0b28409162608543140680a03100c2006000301800894244a0110050400082408c6020040428011a4001104508b800098089600a00022140228100d80a04812011010010280c1504031a4a30036101440418a2c2b2140400003a0404ad8082082008202800829c025622003481234a804232d064a0046c13923c04400c1282cb0025018b150015c50e023800d70100286800000086494600028a489350152027625044a806921017069049084d07b0066c10a90ac0010858838414218000044018a050c800005c05148014b0401018080000c40025051040272140000e01d1246200422300090a702b09806118084ca02816001062c1311707b2040c3652008aa000085c7038cb82c1c70045342a410810c10040101800400e36064844006108a02a00021d2808100200b0823a0460489573423312008e041109b0b6090490858e024c400900000700422160059a415402251461268816002808818349e036924c3c46fd594a6afd88f0c8),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x1501cf09421e019110030181144e080d4954012c401a05580d0510024b524024fc022070444863d081000b64418cce40030c1080046229ed34600002124420c6ae8000306114ec10c080002083244449c0ea854a8128e180d01f468382a48000013530820710a10001340885d27ea3c82c81a00000405030192489900284c06254b09600448c6840b00948d3b3d10802800247424a2141880540005100f4820a8002b223009c9262404811b02500114026904a20160e112b50272083440005544059349820800070401c20321c9e0444140928900256048b9824ac00901a3393661220001c0049511015c100994128051a0821308a0880184188c22e8000d46189872c0208b10041c08252c06804801c0900d8c150ab802a792ac809160001264101442020601618208054a6942a70b040dcc0104110980c4007a987141419802a0010c90406b13500120b930820a031941092144900222bc82007760100301224a71c00926420000ca442a00321846b0243c03006d4009444841114448898d490018a1c6c0e84321291010182188e1294410f80300128200a825ea045489240014cda380500e1400c60c8e004c2032e1b012482221072610c08221f0150441060e00821240005101e950414d220c004b54440c04028a9ac100cc40c260004cd4a2402012508c0248341854c82c1a000230e1603813023a300000502c880a0c4e228050d00930a118156780d0105805e914200308923038232a900001c1f140292004002db0280498802276a01042600e827205982287208c8005110550c31b1c108010c84d02059098400841c6c618550445000988270a20cd02720b803290402b722008c900a06da0010024a0147c1c00004aa620e0424886002144bd00d040580f3540c428648058500a2391828889a050000062e20640e03438620002c1a09950c160920188524020122959900032181198041aca8a010181115690018225941054bc0450001242080383041105407c220818432704022092406c3a60219003898318014380500e2d99400124895902bd20a8020a400600f84110a4388c20c04044a42610b81b1c28c004958c889114441091148015b00601e1206b10c26082a1129800021324801c72922406004037700209ea22004914248414c602820864e824004646b0104984002a00cc141478caf001180c844104019d8102872a14b29500820c34030202114041324000344809aa4f2b00ea85418d80481c00900b01252081c1004688201a70c8c3558000ba2188c10c0088288642082c500a414c8041d4044549001c0002243364e62c048012920ce8903520048a481411143c9c26021c01070000820c944d0115500011608272056a453834022904b20144005206c4090123249c806226a000a82097804500015008c1422921710000a00845e6e5894806810b189100348695230190a004c89a4c060501000002c09a09e2bb25d08816400042847020865640000092a0e0b17c0580c38b40a950ab81c911126082000001841b9443060000bab1821164200003165bca231000841840013998c11368004085e309110702201f92012569200450580d502c011a4015495808391440c0600444c03c214879c057eb628b476067981b8b451b5e),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0x100a40012105020408a2040c0ca1e2520988488df3400081195c1025045c586a24064501358a0002500800a1040c0270081804020010500440002cc1e00050000d80048110102080311011861819a40683dc20a4c151904804d004158319d544b1052a40e000105300185400288828000426ad0a891682201138432b10344015cd1383045a842127304260707c401809e802282db2414a918c0352c0010100300050000024808440000014410e49000213c072841003b9126892928a88262001800002110004a2c0500808002100204c021108065060207c5d98468980946c6800012c4400460204000220848206850022620808000410110831280042180400104011603002904220089431800021810014800805000029a0170400800c1082201021002800b00004586408220010001502430004282204018421080a801d2500b82039098bd2e22c5944960c0f1094a008298d106430006e90b00144b9ce0c89510635e913c504c19951480400000144000000814185198808a0c0490026010429001800a08029294b864340b81108836a880920089408224000c20214220005441f2b2d0188b18022e1828005f4a38156b000048c99a0092a020000001018c01008784806483504804002020010001360301504accb0409104961856412d4004494989a91a10d3a402c8e204e070e2dc0f110048724a0150488f09ca1352440242953106545ca8020045c9c41e01065596e4400004806100000007500417a309aa00140e854420d62580241046410004000104102506882973a40f067905020440243a02800500cc0c482000184480002204ed0201054e4689ad383110101180000440110001b82c10907b8580b20a40300b5c1c1241241c1d680601282680d0ef04841a0ec0004401100000c40404460e5ac8b1395040205b90220000910c0002091819805000a02e12011020504f307812e74a08b0520410400010004131041200d235821150b814002ac862f4100570000000430090000113b4d530403c11c9d100200a9d15304654a12011256429c8788905402927090044781da38703902389a012e5842c4ac8c94910015a41350c349044810699a90540603640004002020010090560930090f0804018c04000000202a4802cc98900006b540e297d000a0c3a200c688c05a6a7c11500022142021800122081488024808ab6088440e816130e94a4a0082800c004a104032004901828808cc50c140800000114000001009454cc19051e44bd63045489839ce91400684bb0006130458ca08029484781834914d1a23a5e8c84e020e80525c00a8084210c010220a10006120540004002208130d100006800a004204022084180080107402ca0000500800940040c20000c61488022104a0060344010400100c21000a460844041000080823220050b0209082200010203100111a40000b1b1480c8b10cdd1f02030530084420190200420008080501a2900044200000c0023208a8a4a48b244ee00410a701e4200049384114000001108092000005000600404001a56018c4a94126da0a200bc80c011f07032106724210ad1060e459d40116046a610e440220b448a85ab210000a088a00150c0065040003812a50469155cc60d41005900904c54192821de0b012cc0c30c4044600820404409000d800050003c19a00011005040020100c080720181042800805200028d6405130122b0d1d1052041d4c40800167d88908c82523c29818102288102050424001280400000000000000000000000000),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x88522080da000694411030a8004a60990c0480c002d16620000442894aa00c50204200128a88c810441628c1cb0a5200104000405022005f224c114a0590080912100c42411044c62022703128004b00a485a00448006d901050c023089210011484485001504c2c088a21c52068000050432060009188260408a09155240430d410504303a1888060106018d4292c0b020052120e90038182300940008991244080c92c88101808083045000a6cb0c011c408804030a28221c201024102443a20d8200c0d2048c10401888009285e44412c8100104c810223000a24500040404c84095293040a15011042837419002838024002820020c189c8c20c1408128068c2d242088482088411985a110130010a1100900f0005e429c842012008151003a89480021804b6412e70804502a400a013068104020204caa204c01115806640106110282082686161018410b000c70400830c6100889290664808628068050090b90800206414400808041c042a1c16e2403120108007084484420c0c03f2060054100408003ad434c68142084051c00c0000f02071040030c2700031ca0082830a2290002a2d00915c383010810652428100002007908c58542ec01882000600240c1031888220928018003250c88101100223ed0308003019361100032102b004420d15100361341c20142c400503d2844800880428008c007001c261504a702c0b1080182e500402504098264024590490a4a048e210c08400c1a82b090948006280d00102b20f80000108ee090320a861080240a4402008904618401553541320218c2000400311a1000827ce18000b00081820a799219d8400180104761500c2801a3100844cc201c2000810101dc0c42280e00004808488b0504e4e0c0010d0902500200088b02b40305ca34a148b018004e00c00c026944001a3c204101baa81802c08040080503520308220c00f0a583401030c8c0206800090230280b44c62b48460001442001b0800c9080011ca84042864c911008484e200a8408a6a02180152809204404d94901010748400181090a403006800281502ea92104a10100001942066101b1481e5004080191289280a3000c80200254c51042001e88120d1007410600426110bd080085000028028570a849009240a98520b201290044a8022020721d04400026206688500002078498120e42004e6a180804b0993580760058001004003018a2078290104342ce2840020280015e120425011401b100456424060019820a66062831c28003082700100a5014042c20c8428e7222058801d101118080c1040c04281200101028004a487de52030224da4a804010040351720909020028858c818004478a00884040ac7042d04300004184e18d9003f886200918245010202012a11808518c2122020041006a00b8064a0088c058220a95022828800480208c0b6444e204442008450308c0080160a4561b080040e848040405201810d0e48228243a1341803841204c1044280046284c40dc8800c910a02a100b4660046d804100c1126282001040a4d4592608881402881600d542820022200b00c074540249114b380001050102c808421dc200e41810008c8882c8c9009291c220a45100074140d2100090868084a340d0040020021aa82a00e20004208c94888223044ca001620aa0a0c700a0a8e009400400c8252a01a10482ed2006006003600001a2129594013108087894c0010090089802d0398c4040d004a8a9502c08020260012a00a470c09e410408301120b0208880082a186a0068104040c5288c48b002404c482c869204504022c102269900028408a82242c869c7f16eea4269bda889701c68),
      (107,29,5,2,0x27816ea9821633397be6a897e1b,0x3c70114000f905040c1c0889a6d000808012a044a44305800101000097f49498800a18814e20121b8405131006111208ee8a10a65623030140015611000200073400005114480020220104620020405801e8001189000814001850200120504004800c0829440000a504c100d1019220304934d442b015c25c86a380ce6410550d020400a88a8864452a80c118533261028a092a40c2800c4188701b111536126204202083813ec4f69082049685060231ac404aa6229186c42900882982401bc02c11040000004001c020104202cc7254e070a350c2614910004004802200c1c4100106041005007040050a000304a40110628a54013600048ba65910270023300220a190c08800109000900c812586001020008210016023012138002800611018001840401581023907804f7200802e990050001610001c20145008702b00007480820b8c43041424128cc324c001003090320b0040208a600825010006ac3421100c15eb112a83a0208c151b018000000004600a0034430cd89a2c22048884013c365266220058a08029aa28803e0ac00180058001244020a050481600484216142024188020022800110a2123204488429c00e380ca8cd20d80524a001a07d0e10cc2222b702189140210100ccaf8064913528628440d1074243ea0040291682120c20a1101ae8d82c2815164c26002901810242019010080804d0808084692c1300a8536aa4110153c850c8811cf07820113c00292848c929000e94ac10042e4896148007a19411c02f08560c34088304000409908510048100490a08569080d0e0255025e805006d0304b200082053200088508000210200094834210000000030e04b20c804ead100080c848d8f0c91050012565201aa026c154208f012e3c42ed2405161481c092114808500640c0114031010200202803800d80014f031100140400400044440b04004cfc064160a60a89c82900c89960346cdaa22003800134006c8000624010100a285110404c00c1400b0c81c008010200002a1e68807180424205a00d58081e8348381687c488600608063152689480a4020448124208000020400040152888002b00d100220220000104008d098895200001081896100025f08b8d404081000d3b2c940d30414521f2413200c22530d002000640a0000541a0412021444493520c0624216c488228944609000a205005304900841400090d1000010084a5019a008100009185004420c060000141c0c0028022310060905021001000d408200a59412020b31a4cacc0d201010600a0000008400c20b086014641001209d200291000010890225000809324040030cac21020800000241000201202a003810419085010010d03100005004014620401601694622848902b000ac2221d2b2290a0b2002411608149c6c963344002154500001040070460240020048840831168000090a02030444430881216cf01e06088580b10006c000a01600958011088028055cb2087400c00c020ca3a8242d862080200108040000450d08a160d201a3c222024603ca0106e41b0c8000089102122400010c30001801c808c44611a1838782604e5092138404e0420c8e1834d180c818098d05416000d4066d0263711100422041829000450211100881803e22040698d020323962821ea94318c0c814800a49e1009861806821422088410000012033088ce16f61340aa88300040018029ac2000010c052300a0000457200242d200ca12000008008411104000e2400240080004181b030130000404020606208890114800144501005113282a0011000940014003080c00200008224006098612210b230a58802109c18b9a80900d06191abc07288042a50208a50268a00c2504190e93755184a0088570084002d1b9400206792a842390300064410000a6002c02020984020a00a2040018800a40000b588b0df480808013a102815215624001083038110044064a2810001000000000000000000000000000),
      (109,25,5,2,0x1752639f4e85b003685cbe7192bb,0x1c4540054ca4808700819806f080280008a827502010030000204ca16548c4c410405209b60418406424c4911c822c2e2780082011001c10a44680e429249580d9c44000809a282000010020202308b0083a49122e540000d20a0004921e19c8084050082088808390224028605230481c1044a823500407625520400320d0980004004840c4a028830e480840000100445003102294188506e00506950150936402049001200112008005462082c4a21020000082524010a1c5011805e0000985814f0a1501c044a282400a48c10c11570806084884010c0aaf42014010801052041c8c24021030024203a0882c210008810024830100000426801041801b01034630320106189a51c004080d10956850403018054aa01cb684558449008231425124598803750c0800c604501144800e0100055202124080090020620540400061c0013260210c860514000c281b486484e0d006033200507525103a519c000152411880895345602301173c602100068061050226204002604ef2852d102425d88202b0e0282887081125400009001098a8000261880e016942285553400002806884c4b0880209004009352018022c05080300900026c0462000202a08c418206c001018745e100258d400b816044009ab43c000930824128e809c072243b054308206824a1828044505192200c80b40201a01080004019180ce80419204d001211f812108004219081008a20a109501802284020820a8100144207000204580582284c0007094460000050820084004802000514b224880c300801428866c654880011401e8128ca2c402104450241070200202c00030223a82061302481040ae9180e18c11048343c0d204480945155016078402100006430800208052080640005090b404018a1c61d6d182507002c2c194100c0930038ccc20c16802002011200a352082020090a0201830500200850026a44032901a00352041280003000005214c00058000000626a02c4480804c0001c4c0018022109a08024600003120082c842200c00191c000190080911a02b230000000d000194250000060000a410256002c04a60112b20050802005060c02028480202082562802440200200b41821998e00648180414c1a1a0070520c5b5c31c28c010168485000130082500820008613000042010f0340554514809102581e160904418c380c4ba81040920643020ae22060001a020020704120511042011a298a40bc014400089531b308a1400806180892269450002009001080208500000311487000190a20d00d1020007021140040a82082010a200c0548428228804084c2100084240fc4240059024c100b980c4c0100008402c0201680980224c5051100a0c2920b020861506e122701c80b8a41208648001e16ac80110340e80158d20043d170c04001b020c11882a0200023101b20004806008501a200c02564801004820088691908b00a0000165550a214b403808c320000a8c8400480001524408708a0a0386a0208dd212045a50a7b9032001023220504300b00042031e74406203516548808c412540001cc52e045257050026603005839093096c0a1800145030984203264001c30001015023020048008124202550004038009144051031800818576008cd1245214620804910d510b69c02a9500c0601050b548458081001c52c8c304026063160406c00c10400b210000040609200408800421a0882e0212006042012189c10250400840140217aa8184010890830087544184189280120a29101c054287940d0c80003d00c4051c284012520800002042291a08231500080244002400490201364854054b05003b0508c14a20460051100400001080938608a029181090010000c85826001025523701005620a91041c090625030a012204e08088820805010809cc3c24900028258000153a24492e080688620202004000020a2c80800111cd80d4924a1380b112841c0044020800f23a1a209c44919213010c1036c825010411918953429902000060040205720a88000a0087b00cc080708092995001511c000000000000000000000000000),
      (113,73,5,2,0x1a75e89ae2121f33e1211d645eb97,0x4b010408600048a0707ccc2c106926114a804aac2838072800800e30910302004049056329020148003003a5004ac63110002411113e03902501101a208400c5001080404058ea42c221c00300008c200410428440240f4a5052880811143c10e4c00401530c4080849196af0142e0c0021c0402419a240e623a010b0a81090cc00040c020510900180408a03e0040401c602704f03262c083108d5124291601010854800803600808160820200440340088daa20319ba900184809d46b904c02e493810001b32033c4028703020c4101a00c0d4a08a666bc0148c023a0038041042a001800041228011008c348114460a5602a600018422d073210480358001920120211208a0f1200590040034940000a004081420230006ea410801202013900b24404800c8d00a8006820e02285425028185602c9a004e111c82402145800000062500c86104013040478a004020403004f082003e1f00080042602cb8105345203029a22302000684a0a3e620a02402d60411205503200c000060082800522e182092f44485115040a0041041a02a8842807204014c04014341280941d404a201102d4029c81020a3010940c805978814cb140c110212b3050507b1540800c41816200682032306300949500000042211808000702802882400c189180a02000400119a00528430109a182102132cc50a83930580082000528ca00c20d001c45528022424080480002022007ac182004108a18040490411112181502000934086034000202001cc124402028000110a2a260834b07608c4401103416414102c8122c218080049200100286178c0000802047852382008010a0080260899120880073001a01d8a01033824e620006c08352800a00040825030218808a41500404054100b06088102160580140414000408cd20882402b43205004804020049400680040d8811281180b41444300488981a2b154018030a00037d22f540800892e140891a60b08814246a8c2890004404410a214823107303ab0b420120a933500198e2004c1801160330998881068201146d000400404b000100c044e488045081021a81002200922b9808082449819588d0090032600480588d4c0c91208080cea2490220040ac204085100893910180400069010010005b144020b04088c8866034400c1900238cc005664a824021686ae067046209422841101100048a18ab12140886832c488143a488008157a25f600028600c01546a2c0c88900611141680c40a4408f81000b001490020100900502616a01208825988100014101400d0342040883068041501010054128808c2060520810002800a56081b000231920e604028dc02c006700088244d88320080284008020e250f10200800018f430a0040024900080c21a2009a04141341604401118837069628322a28440000a020112419c0020200016030816480020540c2444410490100c288410020c1af002202000090081212200a5511c00582180098a500020800d064e0a8519a6421420c2c840610a5002cc400100020280c48c1801208a00a07000080c4221000000549480630626020b002140c1180081546f0505066a420441814699408f4d00981484062820409ca015a0440229015c1480a416144101940102700a108aa02c1041000810544509117a4820c3a25000a090300001802605502441035a012020233e28290b000206222ca06025165040e9a03210008007c3e002087b0060102010028f1010640104309805230000000d14201209c443900249a0350c0a052150a203820b000ac0589800901126804e402024008412bb00062021408100280001496001004d0024782882442024024c000560090426705a210c00032a035287114409618804400a2410000c0028104100e002e20189401eb3328829581802c04118206070a011e60266c00040e493a01904eb15c8090c004aecc6022ad88801601100202083608080360080095084040344a124458846081a326079072031c010100be0288100c0048450201810001980840a868402e2338122cc120101c200183a1407ab4c4908081186540100193841e14440808a5052978120910a10410021880006001c221a12b8d0101008400518010822c04405004e03e44441200044631a90052e106000940204a6350490100206044063800800a700e0a1aa900a944324b041a199f070289000308104069258a17651dede0cc1edee29ba1468),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0x8112a0034e548400a0011810310310c862010104c4a0008512d49112c090282113d020b00242080304340c00a80415689486288920818092781064800220420720061501544c84a084cc108048810003810d5388042845002224100c00c88a4141011bd8820902aa00800024497010c24bb040940e486041040242014802414861a200d0c0121010418a4902809c02152408283c0191200119303050c01042948c2000422c0500180185d78046800005420302591185406800102c60303300824008850c2404882d301060c4190ab223100120010145534848248ac100840ca0c806008a18031a8400081580f2045804904d450218024110887410421c00445280a0b09b314180002e0a00c8000910c01c01e4260820d102700021ac0100803020682083104800001b4882b19a64011184b082c006c00dd0280141810c004284824b4ea8388a0088500a0802020441b04050a408a88ab0040c5a20110016050930002182020804693a81085184000a3110040085022c1b410381429390a80040460c01805414001c1089570e0820422c928000c04a11285804b080326409082d60101010115480233100c061cd868c25092002092422280180013019160209510a1280e6210c0022100092e000f26408504000340088e0442bc2000d1102026010102a0b25289041f10090061940809061201ad91091080601e80005900200010d800810003564c229e8e100b0101104422a44224500696505011021008288100401a0c4321a04b10aa216012980d0020bd000015610a63c0040840456901140108080052ee62812580100204000050004a29c6024026285a1a21a50538306872040880894201484062004100029a98142304500c804f000803c504000f900ac8102904050c8838402e10022100460304884106710744442054240070740c0054c0e0406810824640904803232814508102819a2461000c0c44040c0004403eb09001722c20019502608013400190a6187a2200084214884a00c408014100224b760a000980203d40c48022800e68d018102a01088026093a08489018c6a102804e300e820509002024044c8000010a810942070888bc02a11370009040001050990045108730320f902048092240cf0410c6280200052821a40c499f35850190884104d02000600001088c9204006539680810029000b00a900c665a040398501560022ac8010040059421642700411a0410400828400e184481412053202411c040191101a24528314802c0041130300c4010460827e1401268440800590c50c48064222484803000075243e1008481322b802000005388a0800146450414018138f51015204080309822420841c00ab80810024c4004f40e09840601020850a00d71000a228a481c13080c020410a1401ae2001445148184c11210420e0055c040801262002794100028c8a0828030271ea202a408100003a921f08042409915c010000029c424d0881000b218a18900c844490900618a4016002089818062008230413f0a009028240a64048238080322203448a502ca10b21380208d020820041420070c2018ccb4080730a02ac004559002008008446490200329cb4040801480058054818933e6b0a0321108209a04000c0000102404912067820863140100029410d2e00120800020a132008a210e60641f20226400000854084a10384445e0150899120318d4205009c601d040a12004048011400734680c081500844013049d0428100282004496ec14001300407a8189009a000c8530c3d110004210a44250060180008807d612002e45840032a04c100191940a28408140cd1230800606220200e0e81800a981c080d021048c812090110802301824420833883a222102a1208001f2015902052080a191070805c20080014d4c0a118228064027800401e28a0a7060d0e40811011284029080c400902000028002514e3012013142d0d10d08ad2022802101000a5dcc5024b00200094c0680105e80000ab08531e0020420201051020080341886434096215442c05808088221152211228034b282808813200400021b001020006ac98453d1c200ca0404830900d6c8848840300f40002220404c0202054164a512083e201200c07932042820001a0044702215e10006ac0412a2142501cc42180044200125c06c346128490010492111400c000980c8812105ac020202022a90046620180c38102116494000602508942c02584019315000808c180300a82800382112ae1c10005188802004281160da081c0a149c82c0a1260004304041008d2750210a308220d82028520454455802062d10088000850904969d5071140110a01410040420088c2584160036006e81400a0c08601006040d04106209000003691056334c88600e00f21304106881380010d6008088a501416136628300005c1401900012c024826a2810c012088443a08210e001941900c01143006350800102b01e4099118800900080a2a9a4241245608042010480110a184809105a6020c1883215002a101812c88c2a034000816301819852918400084580a0030030baf008d0010a9204141e00c890008c98182860082290c34401a18024202083149205013806125d8204a0724302082012100a4012082820237b1041205540100004892e0201c086a9c402142280111208060064450e400c2a02a89909410998210091020044a4314449040c0493c0832400110210227a04160048410060868180150082ac3100808262500042896a488960481411022540069ca9080140023020620621968d5f663be69680e8fe96982399054e8),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x94114c603205c007e8002058203040210006090388500409088e94106022c15000231de0003001066f6415800000b00c404748d01802201080b8d00110061540a88218211404001588d331812060248c52000400032048102a031901097347008610300231021004c122d4087091440845418048004280c653600405a0302408019540000088090252653eec2402009083990030012a48a404402432248186800121082114b0a2016034b8801062a04002514280440449840312241514d11320882088088220002891a680841024017c88941212c3040b4c2406011004444c5080154101022008833b0010a1318858d4810d42000800546219543c2120211090060a061102084008000841d38241404888261e0c02a000c12446514012404809988812040e001061981020001042056c304082601321a000c5024431064003a084b8601a100cc08a952041081c00d1a1830018511024c8020d40c084090d222062198000008848b023500224a00160e0123018e6800402200420846a340000800600086a0d1465004c624020a2003ed004040bc4028500807611119760010400910280160200094c90c28040240a0c04ba43265a06854200080405b400000240812cc53020f00c002f0c86282000614c52b0080849010450102c82903208000502820cc462046281c0002904000a20400949c100819c08a0010273a4000892058c40c0802a80fc202121400405831144b09102218408c100270cc1042400315089833d008400e20300289012c002dd208004980270340702b0005ba000c460440a00c0862a01aa01e08008898840028068c0071008011281c52405150a8240048040c48d4b81814a840c2424010c65980881800a041080860622140329886d10c0004004a052810125401a05c04308210c01805cb1044420a098182180242c8908084080061947026042806052006a840105045112c029004980b486218e000a00908c1210256990e069498a030c0000088104400a94e1090b1092299001a08212110c08804801005b2b40544880608a2901d89b05005822000e00108c02040b0c00160418c604801e001e01c411428092c0929812090144b51800a500a094098048161000d0133020009d401a2880a20160008469120046b20008b00002221c210134800388692488082002040c6547826100ce0180b0886c000225080c0e000f0590500080a444230080701400da141901940502856411160c121c0290020498822010e1142024b8240045219414813040010290008c8023217200021c2652a004c82020000390e6150415000204208a2918074a1244c0f08480940000c40ab01008d8b0140360202404c3004d0c0401d00b91059801504008ada61000002c88413f144228013a0b460e1284140480200920d08041410688211561c08d04042911094a8000124284001cba90403d002180081740101a510240600383842b4c10112103c085120088120a450440042c00a42140c0982f01020400162018340d100843ae840088881004b222008c82e108c800420a02c0054089a83f0c112400001880c046a0a00090013d1400a024100110219031014000be08348840044003b000880a0600494a0306c0c200819060045007e2184090401100b40083cc413014330250200020c204c050a10224006206034841cb8021401c91031496c12a8c00104280002a8008116d32020426514400116493200680102a420100c21045c410001c0266009a4008b20a0c6a1003001101a018c945c1900804018b4003812482823081000008515b25010189006a8200c130049850c660032450001a881a2a0114d5402200c8440242a890425001b2894205008a0304200084a880241682820004220a022033c04cda108400401a0925412098d4120120022896c0009c0c00005c0851020000449a4ac0a00139486012020828c4148224c8820004581805c10068c0c31481840010040014a0b11c0a410440095290164884e11a000a0328001045019682081520242300b000413904e41821710208d0085b03200200240060c145c0028290502109e0101a40a9921480080d004110543000808c42014ec90450411008e0182920000a08408102052d02da20814021d0488a02834530c04c8c2082043000104b8002110930509090e1a0940084f000212000230060300c5141412003750018c80543950ab00e0800808482001200e51023060000c8446108c20220a68100c0084120601f4019910f004070913020001124210018c8ce4c818400232122c14501c10044090222816541c22684a200c0c846d2080000b1810e1400200727294018002101200272201040943346821203401040d00210a03106345318318042a00102982408245265818486ea2000024840020b16c05022810080c00010f001518131918010c0c1094080900d2c30302292306d21400ec0041440c0080b8c5840802500048d46316208510002404c894e112101e082182884810444081880886d2008044810c02018300010448e10e4418208096402241c11c510100a422220c44e288208554130f0e910c02184000c040208028a981608b01069502029100408207441d020022271e1105094020c40380008a610026011a0a1498004a1c00c0a0aa006001114e0432216108003026021816a40800361144088181000290092c0030050240f5540204e4081002e12286b6080200030a023450014a2a441104908000508064208e1140c2713808208100a11092040a5286800c0855440800821102210140890daa484808c810222604a00052021140433d0b880001040000824c0844f01aaa14222c2545252810028814000000055b721424a2a4201912a20034e020440242120a2084101042230028918040f40210620da808080908a4048e0428001206dc45401084021700800171028414800f214190100118e801a201d4400584801c809320421844205d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x8383100885124a601949228440230704100b089708342600818100642c10e910d008e000a100002b414ccca0b50000214001c200091401a18476810816e21858028900064781080404102b9000275020808042078883d2200229980400000020199440044bc114e000320f6304000c000831bc130001ca520008a3a4244a008f100522425c510004a0a4062ba0041390030027208017518094104075a88c01200240024004803115ae02047c050c004110642211098220800c280f8d00154430100a0a189185050080c22a800820002390a90510068580228254271000108441500200281e3a815c781400400a8221d02202200af1a03080430163d401101102ec1800008921309530ca90c8491000018360248034864081918cc626040984b0049018011060a87013151008a8c80e1506088018688411d4d0a1000804002142cae2084584006080544593010168080c9a22a0106000c003002052a2281902605115281003000c485d420a4421600200400684225042ba1288133800605224021210091281800732040c0a008c44c840160006802132231005030171014b000224130783209100034a023a109a000020321524899124a84c040000590500044090d148204a148104a2c24088002908cac0ae4408801000801102275035310a24f0c108404014803004a00808420c3c904480381008b03a8881115c0d10081c0122c64086980002281a00160510000658409893c2270802820083090c100414010e443ca8018640a60a00c048480c0141940986004280b061a00094430a50c2290005860d014c408f400404140c11220c0a080800bc408902022606825003b108dc00a4160644040a8800312ba41834004800b060975230004500d10100600c8566c366a1300600808b00b150807240e9004012008025c0938042a36200025003820a64606265041c00a40004405224518c0b02400000090340c62891280160a0009c080898224419101039000506818020aa661023000804003102199541006041804544e210813060c81084722a201823180200c04024033d02f30090080c010062210804161d0822005a004410b868201084213d414080104a00120014820040a0af210140a310002109686061690840008c5028102143800421226074b819121080070a103a047c24020c4914000028923040243e20582c00008148c88382d07044c4a040000d02090d308222008290009410044410cb09044268058c04000482b504800080c68059084c82000840c2212681648443021000413200022090c20364281e0509b010c2411000040301411948013170e8c8012988280c022858105044086205400a81184088282068481041d6214006010240806002846b820811a02230080106f482104bd82004031101644849088a95028c080103140a95110921221450f31204160000780001a081233c28a14058e001885905000000a09a1180071a021808001140a52098edc6412940a20004064c17c0181054810880110812a081803e8323014d40080938402cd0087240400aca0311820007805048811a5881120a01e000418303001c0ab300100210020033540e0030309902813422580510008a01a442c81409924c81409a112c0288004500d221640a04c96060038156600200420040066a81c006060c10003c02824408d2c40890500f00020c06029a801012708059a010e48080159406260be00c082a4084400884095040c01f41930100022814a4131db8c8252814400080ca02c7000c42c82800000504d08c0038d01028a1e624082c0000f00003410246785142242484454a81460400818a054a88849091340446010020de9042097b04008062202cc0820eb10a0030081204030014235c104090b020a08810c40a8015023081105040d0820180a08ca40098b874640094c41406011000441218406c8503c0a13602184822000264100042061109340b242218108002099084d00b18080009056a090001018d00b2110486984111004148004a0802220865848205800010291910705a0e089894080001a05023e120106248a000014491820121f102e0428700084244c0e970322421000e142060a05188001084b43030b48420004628140427a828100209400240029040081415e421084020b0e8411002d0022085c341008422300401808048067a05e6012010180200c420c022a271084098306408423915100c113004154cc2046001008006204332a8200c0b050004e04044c11220c88081c800283400a448a31816048000001206818c5122501100012801c10532303132820e00520002262a100e481d200802401004b812700854680688080300642b361b35098030040458051000625748306800900160c12ea460008a81011303412801d8846e00520b032202058811e800808281822441814101001788111405830d0004a21852861148002c30680a50030c814c140180909018028328130c0089e1138401410041848608020a0087221e58c810d3000045034002c0a20000cb0813122401c0804581d444088ae0688040e0091449e182108080290060094010108418792084656057220440080040088113a81a9885a00088121a29040942902094584811000504d000010190a9244c89254260200002c802e20296000448260f0641220006940474260500462264200b000340109911880281810267000c0a448042420122503000e6408242ea1052210b001002003421128215d09580060040a544503204c0a22a50200600180030402a22c98080b404064d11500830000d10823a9a14200100800428595c4108b0c0088305438098a88045464070a8304400c04900690c810323198c4c081309600920360c00004490984a9865486424880000c1ba044044015e34061008602c7a802202205c220a80100140f1d40ae3c0a0020054110c40004721520a200d0b004504a84e200020800aa2180805050c48c2828040611540048f80a18008220c844221304410018501f18203ad4460090012001200240188ad701001480c574008272006004e41002ea3012829000451d212250047880291212e288002529c000641ec60800180010637826000394c1e9100114cc02000000100cca200225e088f02100808205720004ea0410100840f1100048a00d0c23b40840b710c2c014480031c00142000056829999416a00004280038005844b841a130040c080321608748868041070620110a2494c03292450880460e08258b036d543de7d88cc46f9ef0aadb03468),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x4e8019d92420ab906a004120000820d044c88220423121a8024104890c0a80004462849000200084155401421a4418040610874248508311090204080a2c39c811b011209a28c6402e843408b4812018000410c0510dd6808b1801e39409c4102204880400a0716880a10c520870689093d01388080164408a1401800d004089482d002044320803c2415000114041000cea4457800ca607800890f841028018891c080070410668511206c00020288904043601c083115249963021208849380140902640c0a4808681802660200082806220001561cc160092824caca820a088841340232900528016220a04c2800888080605c2080811400061b000004a902e0c220a825a21c0441038446106c40152083206100f014000022d1c280112530e8c010540050005014c4c00502420c01a820a008802144640000089804ac0a803010304c3cc4022400ca1400bb080154038200828818339272020a2504802086016001d02440131451210022b620120638a04000022a8220c4006c120011c10888088c01200020ca4048882c10e404d890008c803c28101142a7188e02282001784c1000a64010430d068800840348605f4c12480219490018300863cc81818040000a0a4084c2083b443952020410a02300002004c4404a9a30024986c41184290120b40802446845e8702810660404a63410080860224204a9828531009052dc021902cb08808049a8105068001200849a29c05d00d42623012108000004a33280482842801543868a08058400050c2e940822710400034010c82400916681240109701210846402d3842014a0a056610400f06040219c390048e120440172644400000089208de1868408672a20094e001886810c403010a001c2626c14378a815c108a55000d2200000030a7cb903681a0080c42a0014061b051001501c001028128c882482108c80230768044040001504898600030440494404a0086a1009908ac189412bc8a8c380b024401400262010283ba0d54088030e040882106090102c800185154242240408878d0421420588d204421c04600ad4280118081904009855010946ec635a10044400000da018c2d41a1150c1310000861f43a8472ab11e4094050000653c20028022203823d90084424008901440080b00904a0641131205042008b2290f028e8a0721802004484040c705948c00a0ac3002000064007084073288c0110a421003b40d520604083281c28488534089824b84004680ca4046005062090c02580322602604a010005483c80020423878c12010099041542082da2100c00e80801322229018e8a944880560140c4e0c1000401201d2d00a080401460110c1c92218f88c20026490a01299849020b090016008e2920088800420004c060ca81a4040a8a820045b50a1c0c200263404010042041242048202b29110022100020502c840438e0a80018390896500d80031000002e4403234000000884200520340038e5270e00190002248000008a040cb3c0020a993ba4c84290015120104d275030c8900229114a404885002b264018881ea281234038a0c5a0c07a00000402b00147442606900681022c0c8b124218f962480410c0c882a0a008002109a10f04b384884a430fc80004c48402064000081008a600012025009740a8092010070f912a0e41004881c19a90040c01a08800300606b0100498221510c0300a832c900065a530184300214d0c040021850a1304870013a80204040420c009384744016291000000210253a27924000f000a15044a040400402804c980410800cc1cb40ec1222200000880601884020802c08088046000a0d28450011444ea044102c080a490222800472a31003a08c4da4c4207244190484a44c45a80c2220408282c310018400818169928c4025a44c1002e291032200709280e2e0024101198f50000b460858500b00844081502457381a0cd2101255aa080640100a908802c01001211658001450058412688009604524cc1200b03016130021a85034020490a90000040047008e8781110d40101145680c0048943006001844080f510508309a230a8250210188800885c18881400500020104b105a0408286b84b00891059486342208040304300004411040139962be2100b008238504600800100949a0560c004030310410241804404b45a036400832001000c409d48000e9484a02a098c073548111ac620504025800b220520400041204200020ac120029c04848086040609829509028c300108008801202c1b2284849442086000000820128a4405425280490800c8d94114150209cad2400c4e00044180411065e39d0800007108207206206820041203184000482001851c0084f101b4410801010a0070c00d40083b1920a82c01e54480881180459902a470431040a2100080206aa2252982a3c000064c0814461282ad068600280020005418000300303009a1280208829c018096021e0242304801108080141894190089b000e20814c1007445004488400108845302110100220440172314604002808a80392209122351a060628200e0425088108488bb040b8050301a05482900901822350042479a414a010328d8088085008014099a40c1808001cd80580802801b890024888600401510027700c74840201509a000890222802000104a51008004c190800104c942c20019c1080c102d92001402166820841803c94104990a0080d1801c95085199828882824840d820d202008273051090041828001200236688808c10c4001408105a4a090400b1008a05c08c9002100c19434004f200549d1389060021c204809508205940380a30a1860c266025013e602a0002319740f850102030a1048089500000068a1509242427008a0e40210200c6876c8002900341010c5384000181e04f10ba9064d4940000ab001a0893810000aa4c08660842090086840c0960a84471090b493660061906ac001080093c020205080010045361216040865c220012140e64158108210c818406520b700400c11094a9204422af00044569090112120002110b2044134024009a352e001985405700008583440c08047021804a7a000da20ac04a0a00000204840d22a69164260013c0300654400010f0140c480850c9c122004400ab000001082182ac6408a480182060012ca12101c2a4a9128c198454190ca81806a08200000a003018440d19022a1191310a10060000a0420208a10c120188068020445418000a158a498034100400984a020645004101c8c0128060c0860426230050a0141b04d18d80202012c34c1402d2030566c40840904105150d2002045418da001c4500872282940a80024248045080000000000000000000000000000000000000),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x7c8080708a100715212a3802144380404f8011180845090084600264006210090a2101888c20a30008314810a0800414204a3040031410c8102b2d45448153000000ca8122a2b4d40810cc420040571494180c0c060a4a3a8080108cc10028000c86d8594d402b29a1b613000140080ca00a10a80450c11ab5620c288054214014c300942024002c40138001c802340024042900f0cc045000025e24532132891e900002880cc2a1203010111028908108109140888080c0485d200ae1000ca800021021000054c0021d4012cc8002d08008505000e7000a0a10010b40013200c12080880838680c0c05870404404120c0140004010c28841488a6511282114308020002a4180102006202382249107101180102006094a0c020a02e031023c3c3c408c0740504030506810540e4a00b0381122070340149c0a820580440001133a00005856a1a00005cc8800022091088317c4500c2809024050c0288fa30442220ed904480a41900c08103009825012209b704441305520880400900c02400804412a8320898841283428a08352026404ac105142c1482115094204000330440033300088330000810a42e0027890990890140d18b028091099091e400404ac0489600a6704112208399401a4480d480041001009415aa2de4027b455a82900800820006583000268868800000045845900030698052125611c06180820318c041018603886a48489a00508091822847921278851062404280164401958311040184950f0a921802088c1a9802104e19040152340119866200b12a008261c8204400201b18c10486000061208318d8040022302946a0288d800494120a48006c450158a502080a0100810012aad108b554800810080501080166c4105b06c0200cc0100d8368208d9a000410015c01c5a8a9003c009515a3803a8008208244b91046102803161a300502188227489042112804008432020869610404c21002014884e4c26160080826c02484900d9040401a190c9861c0008430400908324c1090020c21000386240044040224021b640c09b610091008088009310a813c063902102801408409c603c81508c200001812680c1c18201060e0c05920600001440d804818280002624246400014181201b02250018248c8c69c0c04080c0e58c4c4906002808486193c10b002506060a400d083c9861210205229815c1000260b3341900020ea0651281011540a4000a0a2030180c045050002502a88219010830425a07600ccc01b81690830420260488a00228120a6040204020650481440051128092494008412908110220425208400a4924048031000084610198e0071980862100008c012e110858804106182a3315061820804684221cd5270000f6400190480120980026f0000e4ab04030002810850f00d02c03c284205000300850c3a10083000900105a08009000c10085c30aa028c402442120040a14080121089008c501500880125c02040104d9b208020403a4801100805802330002388220841104710003310068041409c02180440311800188c02201840390283a10c2410130c008385e870400c3202090c2160040008870996228006001446990e1100020083a88025282449502285102a4890529004570318c84113124c9002800140093248c8821318cc02050210901a50220011029602421028100d0448ce085080384000000021c010a107312209dc4d280a00800a882310454004014052c8ee092c436200001d38a024051cb8000046c23490240c016230aa56204210811a954311a00c09003c14820000701a0019800580e000041283c081020e340001018a22311146020000b1c102052b892c00350100000000000080ac003491d4b002d15b1010201d680005ae01020236a2d002e1400091400013183000c18c8000289000287f0a00048a000098c180060c64000144800143e005a2b62020403ad0000b5c0204046d45a00495c496001a808000000000004056001a48ea502041c68000203144462228c040001638204081e0a410000380d000cc002c07000020941e04481802c46154ac40842102352a8623401812049621b100000e9c5012028e5c000023611a483b89a50140100151046208a80080280a591dc0224670428401c2000000010e00850839891058040a04212034a0440022052c04842050201b8c642089892648014000a00499246441098c60751004a504892a0450a20549120a52008ae000200044384cb114003000a234c8708800100742184820261801070bd0e080186404121842c0a04e010c0220188c000c4601100c201c814100b004660004710441082208e200066200d0080440092e010200826cd904010201d24008805405188048842400814281002421120118a02a861d08041800480082d04004800608042e185080600050210a1e01a05807850840a0006010ea9380007b2000c82400904c00137800072559c2210b100820c3054662a0c3041008d08443840188000423080cc70038cc04310800046009012492801082521022044084a410801492480a4450011409053020102010328240a200288943202106084b40ec0199803702d210608404c008aa05200050510180c06022828001281544140a45302b820004c166683200041d40ca2502042430c9e08580128303052006841e4c309080a0030491918d38180810181cb1898920c0050206c0240c14000131212320000a0c0900d811400003024d01838304020c1c180b240c000029885409e031c81081400a04204e301e40a8460800880804480436c818136c2012201011001230e0004218200484192608480106108001c31c984c2c010104d804909201b20808034321931089402004219010434b0820261080100a4425048972208c2050062c34600a0431044e9120820800ae00e2d454801e004a8ad1c01d400410002cd8820b60d80401980201b06d0411b3400040500804080095568845aaa400408040280860528d40511b00092824149000d88a02b14a042200100d8c60824300003090418c6c0200111209c320802a46802330cc40162540104c3904200cac1888200c24a8785490c0104460d4c0113400a1012304508f2424f10a20c48085002c89092b08e030c041018c602080c301c435242400cb060004d10d100000008b08b200060d300820800804a0ad516f2013da2ad41480400410009580912c014ce0822441073280348901a9010013c484c84480a068c581404884c848f2002a128408000660880066600110660001021485c420941a145041a9013202560828a160a4108888260aa411008012018048010088255064113076c82240520c80604081804c12809104db822211062f88a01850120480a180511f46088440220000899d00002c2b50d00002e6440001104d020a81c9401607022440e0680293815040b05060105017018811e1e1e204603a0282018284830020400c40470449220e20230020400c12a0002008614420a445328894108a184010001401824101101070d018180b0e08088082418026400168400428280073800505080085a00099a4015c2001950000420420000a980043a8025d09018080888144840840848a044404060242e19808a00004bc48a64265123d200005101985804a101200162009c000e4011a00120214807194014215008a182356ac4185100a84280298080140006436c2ca6a01594d0db098000a004198840080ae29283018180c1494750100211984081596a2a240a9800000654091515a6a04088414600106290214100082840946080062821888c042284804230013200310804851080c4440f90100e114200e2a42547004288700809f013d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-7599) 9800 2174 52176 256 classes (47,44) 1085 1084 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12401Form49

namespace FusedCofactor12401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2718107920) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12401^2) : False := by
  apply PowerfulCofactorCharts.exclude 12401 2718107920 112 [(-7599,9800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12401Form49.verified
end FusedCofactor12401

namespace FusedCofactor12409Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2716939564 (-2041) 12240 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 2716939564 2172 52128 (-2041) 12240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2041) 12240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,6,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,6,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x52040218508013100301424a8a24680c5008900462c0c0101405280260882060153022101018a2006039116180404520520620a2140240e0c0235a101123428d1000117810480114682989e20020064a0ba6000203380418000981146894c14413104904782d00a202828c048484051600e2c00012001a02d1800c00480040162461a00cda8008c0129104248944200100c0a0c208160420208c6088880000882cc532c2d10008b00a10280031664105aa0583144002c50000861a2194410004405c200051011222840680d00a021406408640824040143115b28000388104328901eb0214430802f430220a1321028724808a52c306a01084013800e0020000f86c20c058004c8490088008c25f04050d2085603210d1108c108b022571011010a21215910e0611404121228188201038994210249ca238480013804b601b020100175328c1181a001822000012c9004b4120700a206064ad00116500556a0000013100205808402c14322801a04a3088801b08010088360660408061a4952406880b1214002260040600b4091dca130809c08883120620b44d50801328600010806310a2dc8080a008c41800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x42200401286862ccd001300510b41490410900c5c0024501122250428324436002ad34080805850008626429808030c4022ca10409610a50c8010cb00240640480b0041c20085441003398c002206f01260b310c130680380411428020188001e09ca00605098e20200828310004a010018368314d8922082828360c5032c104090c10124e86c15801000053c215d000581411484a0a1100620939100e87010d1450031c1422000002864339008d014cac00071421310c09b18152802028344c11885502104e032503c360107284c00020c68c0001102533252940000918132116a0034840948c0030c405412e00cad000212502613090028612012019800d92008221251a03a11400408820a2210802ad330014408a42081335400446018e82182100344306201b3600a3808228046206804a69048c494000151581082a2282212800ce3800ba022402e80ce98002402068548d048110040cc518001e0620050a00000c87a0804ab828001603100c8805408806702143001028c04140023016a201747828c04a08201e41000040047700c891b0ac28004035024002848d0a0f500802500038c00083441608981228412011484120510482902308c22a20005865614022828c0805064290785442208074254360220a048004003341b60cc400401008d31811c804401a29124249426900306d0c41022835301422030c01002ca0e280542468008310208361022881268121162a0290042b8282980a00ca40984103002009331614100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2041) 12240 2172 52128 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12409Form72

namespace FusedCofactor12409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2716939564) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12409^2) : False := by
  apply PowerfulCofactorCharts.exclude 12409 2716939564 112 [(-2041,12240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12409Form72.verified
end FusedCofactor12409

namespace FusedCofactor12433Form63
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2713442014 (-4495) 11592 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 2713442014 2172 52128 (-4495) 11592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4495) 11592 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,6,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x921500056f704c00211120254101826134080318f512a584146146641444892c5a09e4601108044080054a1852468883948a128020c004852e0010881da41140dc42888a008090828a030006c00a490400a3a075200c70034224403130000038440404984840122070b16201108f61250490b5608c701008cc8d832297314103820004c00003a814c7e20682083ac104c5c83c1c118a044d4aaa0385034616805191400542830011014092028100260c042e349c0c2801a2840d00a6c68cac442b0690811a63285e500d241a42114a7b81c421700048030228038a80010c300012009210a00004050040e559a9400010104068100c8501a80010426911502a47c044a3ac0d2080025780001650208209c0a0100810a10c60000c8088448424824304030a410101881247b780062400070140900462143000001e88620001d86884004004008c240cd09261b8759b040a22a06204a0189222040101018881d5832c6465101e430ea490010098020a0044d25231021a0f1264804500010892228824223bc1a07840d9110d4001000000e1012102620804c0100410e00a040282013b2acb261002202044e054022b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x1180c8285a2c7254158fc90b071c66119117240a275431163b05600b0b1245130b015f014261c4079417323692d66633673c8194548398862c17f0005f53538510143505d016b4b34e8d5a0126360b2f966480e1038fc00d22951215b5bd0043512040a8baf0222a60188a51030ab5b220d9020407c1b0ce414700688d9a7f00cd1c16289607bb15172068cd38c2dc20421db006204492b2c8de15a58d50984a420e1a6c64184a2561b83ca9c1520c399681202396dfe1051524f230b584100630a28b1d33f91710f04110fb840505ca06ca916c98d4a02322ad7c455d81178e86994446ab6ab1114cb0b8f440dd511f5aa26202958c9b44a9b029d05010ef84410784744fe65c68a286300410d6862792545043fdb4e20240b4ce182541ca9e0ec352290c131b2c3821290c8558d2d43d89a6a491023006dc21021da18e598b0274546ef0348a341c59807f2cd88b0071413986c1f010204d8226d6a86045288c032a2207ae8a81024561005ed6d42454a25801f8e043809334fa683632402d58b96696b405d056140450e5657d0007f41a308ce09514c09e73663335a4b6267414f011c321407d4068645124686803506e3446157228127444c4331c706849f8d415271a2d0a0980c4000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x16b9024100642a2a02c0600216c810808002a00b140121487a8048202121907c318401402920458210620326221920250a11601080005b02100f100ac04434510400a20c8502a430055c1212c00d00e3d02204208391940150002030c04202002080da36204681022a1c0044504004b05604aaa906040320d19032a012905236a2004423c00642e58801802908c00a12222502104830c1a002134c408511c91c0021004280c04f60200888164b6c00a816201200e29806c02cb0000e0d90a844d60ad004a020910608404068a28c20a7110115842307422501283004280009d0305001c35404400023273e1206200804702921058010d81180204906840c241204c0038c43400048401870202848530dc4010f00a18292800088203284046f9484312010424a1a0662118092809340049c8281020f00420bc84212240049021cc988882100b2146401ac5c51420004203000452b008c84000128164802aa30a2848a2c010801c010180048f0480811328110d010540262044be1218004002c10082011c080036e90ac00a217202084230226442a3320414284228940664c400004108901002146422032908414040a01464192a800024090028f3040a228401183909d12048c07249400860e616c20a1a842040c104600811a202100d49020aa304241804086802ea0430a00c641fc20c001008e4824b4482204c60000224286c106280721824400080700096ca20530892aa2c18140900984889074e510020041620862042c022080000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4495) 11592 2172 52128 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12433Form63

namespace FusedCofactor12433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2713442014) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12433^2) : False := by
  apply PowerfulCofactorCharts.exclude 12433 2713442014 112 [(-4495,11592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12433Form63.verified
end FusedCofactor12433

namespace FusedCofactor12457Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2709955700 (-11305) 5232 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 2709955700 2170 52080 (-11305) 5232 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11305) 5232 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,6,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11305) 5232 2170 52080 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12457Form24

namespace FusedCofactor12457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2709955700) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12457^2) : False := by
  apply PowerfulCofactorCharts.exclude 12457 2709955700 112 [(-11305,5232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12457Form24.verified
end FusedCofactor12457

namespace FusedCofactor12473Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2707637702 (-10425) 6848 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 2707637702 2170 52080 (-10425) 6848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10425) 6848 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10425) 6848 2170 52080 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12473Form32

namespace FusedCofactor12473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2707637702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12473^2) : False := by
  apply PowerfulCofactorCharts.exclude 12473 2707637702 112 [(-10425,6848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12473Form32.verified
end FusedCofactor12473

namespace FusedCofactor12497Form41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2704169984 (-9135) 8528 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 2704169984 2168 52032 (-9135) 8528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9135) 8528 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,6,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xc7068001a0a3409880c8a048861161002c204b410940202891e60711012a1006186500542038131620042070021635388684000012a9508610869780054000a051c8c20b0091d2001c68c8848b4202100112c08d2442c200802b04204585130104d3500238640142c20891143402c482449208004cd008620640471828c81082f20401340d13003080289b050010561ac24108168a081c9011480335008d04029305668240102041c2100c2088111a2acd800e07a06000302217300032c51038692104004901cc4c820488184c04c040268166031202240108800fb9801134b14b8090008084a0804e2928468302344e2020420910384221b2801140c029c4303081031b180e260020404300c041c067808084d8686110a06a001440862b42c0994440522680082b1320008855106ca1812050245019b04c4610a00805f0500a1580108011142518a4080a80680a285a405c07b0149020540084260140a140981d102720001224e418802e414d08604250124246a004a0a09a02400a4076902609460022982510244324c07410264241e008487040880a218e080d440022c588158b4000250d45548202045d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x2821450008200010401189590b000000aa200008001444080c04180804102440022089000083c2444208240300108400480841818d091009c0009019080000020c3085081200064150e3000400090194c012421000803024042404248012400880024104008600001c0308050040400c0202d82000043800000f0a5800a8000244225002c4400500c4002120000014948400508142800002a84e00044c009840814050200020180e0866008048980006681005804000e0800400a04402025404193880088402081010448081200410042b00c221300020410e892290000ac0020820005d80dd0002082001a80004a248b8410200064221806a10040002408091040408a01088008e4c101120201102801000a3800100d0040b30000c8900803308300c020002050140c10c801910003908a00000a140850010949400000242009180500111a005221120000a800d285800000e1000020da020180101005008601c00003080104120008801240092101210120600801421240194c04800100063854130002008508618200000284c048001c8044858c0c1080900108400601208211121a0800048822001120410080c1018081114000800022a808000684d48c401000002080051420a3713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9135) 8528 2168 52032 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12497Form41

namespace FusedCofactor12497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2704169984) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12497^2) : False := by
  apply PowerfulCofactorCharts.exclude 12497 2704169984 112 [(-9135,8528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12497Form41.verified
end FusedCofactor12497

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table12289 : choices 1536 32 [12289,12329,12377,12401,12409,12433,12457,12473,12497] #[0,3,5,7,3,0,13,3,11,47,3,0,5,3,0,0,3,5,0,3,59,0,3,0,7,3,0,5,3,19,11,3] := by unfold choices; decide +kernel
theorem exclude12289to12545 {b k x y : ℕ} (lo : 12289≤k) (hi : k<12545) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table12289 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor12289.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12289^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2734597873^3*12289^2).trans z)) limit
  · apply FusedCofactor12329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2728679948^3*12329^2).trans z)) limit
  · apply FusedCofactor12377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2721620540^3*12377^2).trans z)) limit
  · apply FusedCofactor12401.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12401^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2718107921^3*12401^2).trans z)) limit
  · apply FusedCofactor12409.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12409^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2716939565^3*12409^2).trans z)) limit
  · apply FusedCofactor12433.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12433^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2713442015^3*12433^2).trans z)) limit
  · apply FusedCofactor12457.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12457^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2709955701^3*12457^2).trans z)) limit
  · apply FusedCofactor12473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2707637703^3*12473^2).trans z)) limit
  · apply FusedCofactor12497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2704169985^3*12497^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor12553Form3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2696121637 (-12535) 672 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 2696121637 2164 51936 (-12535) 672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12535) 672 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,6,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12535) 672 2164 51936 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12553Form3

namespace FusedCofactor12553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2696121637) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12553^2) : False := by
  apply PowerfulCofactorCharts.exclude 12553 2696121637 113 [(-12535,672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12553Form3.verified
end FusedCofactor12553

namespace FusedCofactor12569Form5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2693833091 (-12519) 1120 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 2693833091 2164 51936 (-12519) 1120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12519) 1120 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,6,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12519) 1120 2164 51936 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12569Form5

namespace FusedCofactor12569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2693833091) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12569^2) : False := by
  apply PowerfulCofactorCharts.exclude 12569 2693833091 113 [(-12519,1120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12569Form5.verified
end FusedCofactor12569

namespace FusedCofactor12577Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2692690638 (-12065) 3552 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 2692690638 2164 51936 (-12065) 3552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12065) 3552 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,6,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12065) 3552 2164 51936 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12577Form16

namespace FusedCofactor12577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2692690638) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12577^2) : False := by
  apply PowerfulCofactorCharts.exclude 12577 2692690638 113 [(-12065,3552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12577Form16.verified
end FusedCofactor12577

namespace FusedCofactor12601Form51
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2689270534 (-7399) 10200 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 2689270534 2162 51888 (-7399) 10200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7399) 10200 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7399) 10200 2162 51888 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12601Form51

namespace FusedCofactor12601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2689270534) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12601^2) : False := by
  apply PowerfulCofactorCharts.exclude 12601 2689270534 113 [(-7399,10200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12601Form51.verified
end FusedCofactor12601

namespace FusedCofactor12641Form79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2683594420 (-159) 12640 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 2683594420 2160 51840 (-159) 12640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159) 12640 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159) 12640 2160 51840 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12641Form79

namespace FusedCofactor12641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2683594420) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12641^2) : False := by
  apply PowerfulCofactorCharts.exclude 12641 2683594420 113 [(-159,12640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12641Form79.verified
end FusedCofactor12641

namespace FusedCofactor12689Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2676822471 (-4239) 11960 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 2676822471 2156 51744 (-4239) 11960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4239) 11960 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4239) 11960 2156 51744 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12689Form65

namespace FusedCofactor12689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2676822471) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12689^2) : False := by
  apply PowerfulCofactorCharts.exclude 12689 2676822471 113 [(-4239,11960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12689Form65.verified
end FusedCofactor12689

namespace FusedCofactor12697Form59
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2675697963 (-5735) 11328 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 2675697963 2156 51744 (-5735) 11328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5735) 11328 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,6,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5735) 11328 2156 51744 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12697Form59

namespace FusedCofactor12697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2675697963) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12697^2) : False := by
  apply PowerfulCofactorCharts.exclude 12697 2675697963 113 [(-5735,11328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12697Form59.verified
end FusedCofactor12697

namespace FusedCofactor12713Form13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2673452484 (-12375) 2912 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 2673452484 2156 51744 (-12375) 2912 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12375) 2912 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12375) 2912 2156 51744 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12713Form13

namespace FusedCofactor12713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2673452484) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12713^2) : False := by
  apply PowerfulCofactorCharts.exclude 12713 2673452484 113 [(-12375,2912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12713Form13.verified
end FusedCofactor12713

namespace FusedCofactor12721Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2672331510 (-11921) 4440 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 2672331510 2154 51696 (-11921) 4440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11921) 4440 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11921) 4440 2154 51696 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12721Form20

namespace FusedCofactor12721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2672331510) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12721^2) : False := by
  apply PowerfulCofactorCharts.exclude 12721 2672331510 113 [(-11921,4440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12721Form20.verified
end FusedCofactor12721

namespace FusedCofactor12769Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 2665630259 (-12319) 3360 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 2665630259 2152 51648 (-12319) 3360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12319) 3360 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12319) 3360 2152 51648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor12769Form15

namespace FusedCofactor12769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2665630259) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12769^2) : False := by
  apply PowerfulCofactorCharts.exclude 12769 2665630259 114 [(-12319,3360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor12769Form15.verified
end FusedCofactor12769

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table12545 : choices 1568 32 [12553,12569,12577,12601,12641,12689,12697,12713,12721,12769] #[5,0,3,0,0,3,7,0,3,11,5,3,0,7,3,5,19,3,0,0,3,0,0,3,47,5,3,7,0,3,5,11] := by unfold choices; decide +kernel
theorem exclude12545to12801 {b k x y : ℕ} (lo : 12545≤k) (hi : k<12801) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table12545 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor12553.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12553^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2696121638^3*12553^2).trans z)) limit
  · apply FusedCofactor12569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2693833092^3*12569^2).trans z)) limit
  · apply FusedCofactor12577.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12577^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2692690639^3*12577^2).trans z)) limit
  · apply FusedCofactor12601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2689270535^3*12601^2).trans z)) limit
  · apply FusedCofactor12641.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12641^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2683594421^3*12641^2).trans z)) limit
  · apply FusedCofactor12689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2676822472^3*12689^2).trans z)) limit
  · apply FusedCofactor12697.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12697^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2675697964^3*12697^2).trans z)) limit
  · apply FusedCofactor12713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2673452485^3*12713^2).trans z)) limit
  · apply FusedCofactor12721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2672331511^3*12721^2).trans z)) limit
  · apply FusedCofactor12769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (12769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤2665630260^3*12769^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt11265:k<11521
  · exact exclude11265to11521 (by omega) (by omega) pr co eq lim
  by_cases lt11521:k<11777
  · exact exclude11521to11777 (by omega) (by omega) pr co eq lim
  by_cases lt11777:k<12033
  · exact exclude11777to12033 (by omega) (by omega) pr co eq lim
  by_cases lt12033:k<12289
  · exact exclude12033to12289 (by omega) (by omega) pr co eq lim
  by_cases lt12289:k<12545
  · exact exclude12289to12545 (by omega) (by omega) pr co eq lim
  exact exclude12545to12801 (by omega) (by omega) pr co eq lim
