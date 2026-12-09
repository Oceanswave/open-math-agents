import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
import Mathlib

/-! Certify a congruence class of quotient sums using prime subset sums and a sparse bitset recurrence. Credit: @Oceanswave. -/
namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
def W (p : ℕ) := p^4/240
end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

end PrimeFourthCover






namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal

namespace PrimeFourthUniversal.Compact
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
def sums : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182, 2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161, 3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009, 6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683, 11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089, 17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410, 25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891]
def base (t : ℕ) := sums[t]?.getD 0
def width (k b i j : ℕ) := if j≤k ∧ i+k-j≤132 then b-(base j+(base (i+k-j)-base i)) else 0
def build (k b : ℕ) : List Shape := inputs.zipIdx.map fun (d,i) =>
  (List.range (min (i+1) 75+1)).map fun j =>
    (width k b (i+1) j, if j=0 then 0 else d-(inputs[j-1]?.getD 0))
def guard (k b : ℕ) := b-base k

theorem single {r b k h : ℕ} (at0 : base 0=0)
    (al : compatible 75 base 1 inputs (build k b)=true)
    (v : validChain [(guard k b,0)] (build k b)=true)
    (selection : solo r k h (b+h) 75 base=true) (opt : (k,h)∈options r)
    (fits : k<(terminal [(guard k b,0)] (build k b)).length ∧ b+h≤base k+h+(slot (terminal [(guard k b,0)] (build k b)) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r=b+h-ones (b-base k) (answerWord (build k b) k (b-base k)) :=
  bounded_count base at0 _ _ al v selection opt fits rlo small lim above
end PrimeFourthUniversal.Compact

namespace PrimeFourthUniversal.Cross
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide PrimeFourthWindows FullCountInput
open scoped Classical
def readWord (k b : ℕ) := field (fastRow (Compact.build k b)) k <<< Compact.base k
def certified (k b : ℕ) : Prop :=
  compatible 75 Compact.base 1 inputs (Compact.build k b)=true ∧
  validChain [(Compact.guard k b,0)] (Compact.build k b)=true ∧ k≤75 ∧
  k<(terminal [(Compact.guard k b,0)] (Compact.build k b)).length ∧
  b≤Compact.base k+(slot (terminal [(Compact.guard k b,0)] (Compact.build k b)) k).1
instance (k b : ℕ) : Decidable (certified k b) := by unfold certified;infer_instance

private theorem read_general (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (ss : List Shape) (K guard k b q : ℕ)
    (a : compatible K base 1 ds ss=true) (v : validChain [(guard,0)] ss=true) (size : k≤K)
    (len : k<(terminal [(guard,0)] ss).length) (width : b≤base k+(slot (terminal [(guard,0)] ss) k).1) (low : q<b) :
    (field (fastRow ss) k <<< base k).testBit q=(whole ds.reverse k).testBit q := by
  have e := shifted_bit K base at0 ds ss a guard v (k:=k) (q:=q) (b:=b) (h:=0) size len (by simpa using width) low
  simp only [Nat.shiftLeft_zero,Nat.add_zero,fastRow_eq] at e ⊢
  exact e.symm

theorem read_bit {k b : ℕ} (cert : certified k b) (q : ℕ) (low : q<b) :
    (readWord k b).testBit q=(whole weights k).testBit q := by
  obtain ⟨a,v,size,len,width⟩ := cert
  rw [same]
  exact read_general Compact.base (by decide) inputs (Compact.build k b) 75 (Compact.guard k b) k b q a v size len width low

def both (j k b : ℕ) := capWord (readWord j b ||| readWord k b) b

theorem counted {j k r b : ℕ} (lo : certified j b) (hi : certified k b)
    (o : options r=[(j,0),(k,0)]) (rpos : 0<r) (small : r<240)
    (cap : 240*(b-1)+r≤340250525752) (width : b≤1417710524)
    (tail : ∀ q,b≤q → 240*q+r≤340250525752 → Reach k q) :
    missed r=b-ones b (both j k b) := by
  have bits (q : ℕ) (qb : q<b) : OMA.S_oeis_a121571.Rep (240*q+r) ↔ (both j k b).testBit q=true := by
    rw [option_whole small (by omega),o,both,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qb,Bool.and_true,Nat.testBit_or,read_bit lo q qb,read_bit hi q qb,Bool.or_eq_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨i,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,hit⟩
      · exact Or.inl (by simpa using hit)
      · exact Or.inr (by simpa using hit)
    · rintro (l|h)
      · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using l⟩
      · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  have sz : both j k b<2^b := by
    rw [both,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (both j k b)
    (by simpa using sz) (by omega) (fun q qb => by simpa using bits q qb)
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,limit,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach (k:=k) (h:=0) small limit (by simp [o]) (by omega) (by simpa using tail q high limit))
    · rintro ⟨low,no⟩;exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq];simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Cross

namespace PrimeFourthWindows.SplitCount
open Finset PrimeFourthWide

def bits (x : ℕ) := x.bitIndices.toFinset
theorem mem_bits {x i : ℕ} : i∈bits x ↔ x.testBit i=true := by simp [bits,Nat.mem_bitIndices]
theorem card_bits (x : ℕ) : (bits x).card=x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem pop_separate (x y : ℕ) (dis : ∀ i,x.testBit i=true → y.testBit i=false) :
    (x ||| y).bitIndices.length=x.bitIndices.length+y.bitIndices.length := by
  have e : bits (x ||| y)=bits x ∪ bits y := by
    ext i
    simp [mem_bits,Nat.testBit_or]
  have no : Disjoint (bits x) (bits y) := by
    rw [Finset.disjoint_left]
    intro i a b
    have e := dis i (mem_bits.mp a)
    exact Bool.noConfusion (e.symm.trans (mem_bits.mp b))
  rw [←card_bits,←card_bits,←card_bits,e,Finset.card_union_of_disjoint no]

theorem pop_shift (x s : ℕ) : (x <<< s).bitIndices.length=x.bitIndices.length := by
  rw [←card_bits,←card_bits]
  symm
  apply card_bij (fun i _ => s+i)
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact mem_bits.mp hi
  · intros;omega
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Bool.and_eq_true] at hi
    refine ⟨i-s,mem_bits.mpr hi.2,?_⟩
    have := of_decide_eq_true hi.1
    omega

def mask (w : ℕ) := (1 <<< w)-1
theorem mask_bit (w i : ℕ) : (mask w).testBit i=decide (i<w) := by
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def holesAbove (b s low : ℕ) := (mask (b-s) ^^^ (low >>> s)) &&& mask (b-s)

theorem split_bits (b s low high extra h : ℕ) (late : b≤h) :
    let A:=low &&& mask b
    let D:=holesAbove b s A &&& high
    ((((high <<< s) ||| (extra <<< h) ||| low) &&& mask b).bitIndices.length)=
      A.bitIndices.length+D.bitIndices.length := by
  let A:=low &&& mask b
  let D:=holesAbove b s A &&& high
  change _=A.bitIndices.length+D.bitIndices.length
  have needed (i : ℕ) (seen : s≤ i) : D.testBit (i-s)=
      (decide (i<b) && (!(A.testBit i) && high.testBit (i-s))) := by
    dsimp only [D,holesAbove]
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,mask_bit,Nat.testBit_shiftRight,Nat.add_sub_of_le seen]
    have less : (i-s<b-s) ↔ i<b := by omega
    by_cases inside : i<b <;> cases A.testBit i <;> cases high.testBit (i-s) <;> simp [inside,less]
  have eq : (((high <<< s) ||| (extra <<< h) ||| low) &&& mask b)=A ||| (D <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases cut : i<b <;> by_cases seen : s≤ i
    · rw [needed i seen]
      have early : ¬h≤ i := by omega
      simp only [A,Nat.testBit_and,mask_bit,decide_eq_true cut,decide_eq_true seen,
        decide_eq_false early,Bool.false_and,Bool.or_false,Bool.and_true,Bool.true_and]
      cases low.testBit i <;> cases high.testBit (i-s) <;> decide
    · have early : ¬h≤ i := by omega
      simp [A,Nat.testBit_and,mask_bit,cut,seen,early]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen,needed i seen]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen]
  have dis (i : ℕ) (lo : A.testBit i=true) : (D <<< s).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases seen : s≤ i
    · simp [seen,needed i seen,lo]
    · simp [seen]
  rw [eq,pop_separate _ _ dis,pop_shift]

end PrimeFourthWindows.SplitCount

namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide

abbrev Block := ℕ×ℕ
def probe (s : ℕ) (v : Block) (i : ℕ) := if i < s then v.1.testBit i else v.2.testBit (i-s)
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
def upperMove (s w d : ℕ) (v : Block) :=
  if s ≤ d then move w (d-s) v.1 else
    unionWord (capWord ((capWord v.1 s) >>> (s-d)) w) (move w d v.2)
def blockStep (s w d : ℕ) (a v : Block) : Block :=
  (unionWord a.1 (move s d v.1),unionWord a.2 (upperMove s w d v))

theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]

theorem step_bit (s w d : ℕ) (a v : Block) (i : ℕ) (small : i < s+w) (half : w ≤ s) :
    probe s (blockStep s w d a v) i=(probe s a i || (decide (d ≤ i) && probe s v (i-d))) := by
  by_cases first : i < s
  · have left : i-d < s := by omega
    simp only [probe,if_pos first,if_pos left,blockStep,unionWord_eq,Nat.testBit_or,move_bit _ _ _ _ first]
  · have ix : i-s < w := by omega
    simp only [probe,if_neg first,blockStep,unionWord_eq,Nat.testBit_or]
    congr 1
    unfold upperMove
    by_cases big : s ≤ d
    · rw [if_pos big,move_bit _ _ _ _ ix,if_pos (by omega : i-d < s),show i-s-(d-s)=i-d by omega]
      have same : (d-s ≤ i-s) ↔ d ≤ i := by omega
      simp only [same]
    · rw [if_neg big,unionWord_eq,Nat.testBit_or,cap_bit,Nat.testBit_shiftRight,cap_bit,move_bit _ _ _ _ ix]
      have base : s-d+(i-s)=i-d := by omega
      rw [base]
      by_cases clear : i-d < s
      · simp [clear,ix,show ¬d ≤ i-s by omega,show d ≤ i by omega]
      · simp [clear,ix,show d ≤ i-s by omega,show d ≤ i by omega,show i-s-d=i-d-s by omega]

def table (s w K : ℕ) (ds : List ℕ) : List Block :=
  ds.foldr (fun d old => old.zipWith (blockStep s w d) ((0,0)::old)) ((1,0)::List.replicate K (0,0))
theorem table_size (s w K : ℕ) (ds : List ℕ) : (table s w K ds).length=K+1 := by
  induction ds with
  | nil => simp [table]
  | cons d ds ih => change (List.zipWith _ (table s w K ds) (_::table s w K ds)).length=_;simp [ih]

theorem table_bit {s w K k i : ℕ} (sp : 0 < s) (half : w ≤ s) (small : i < s+w) (size : k ≤ K) (ds : List ℕ) :
    probe s ((table s w K ds)[k]?.getD (0,0)) i=(whole ds k).testBit i := by
  induction ds generalizing k i with
  | nil =>
    cases k with
    | zero =>
      by_cases h : i < s
      · simp [table,whole,probe,h]
      · have z : (1:ℕ).testBit i=false := Bool.eq_false_iff.mpr (fun t => (by omega : i≠0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp t))
        simp [table,whole,probe,h,z]
    | succ k => simp [table,whole,probe,List.getElem?_replicate,show k < K by omega]
  | cons d ds ih =>
    let old := table s w K ds
    have l : old.length=K+1 := table_size _ _ _ _
    change probe s ((old.zipWith (blockStep s w d) ((0,0)::old))[k]?.getD (0,0)) i=_
    rw [List.getElem?_eq_getElem (by simp [l];omega),Option.getD_some,List.getElem_zipWith]
    rw [step_bit _ _ _ _ _ _ small half]
    have eq (j : ℕ) (hj : j ≤ K) (t : ℕ) (ht : t < s+w) : probe s old[j] t=(whole ds j).testBit t := by
      have e := ih ht hj
      change probe s (old[j]?.getD (0,0)) t=_ at e
      rwa [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
    rw [eq _ size _ small]
    cases k with
    | zero => simp [whole,probe]
    | succ k =>
      simp only [List.getElem_cons_succ,whole,Nat.testBit_or,Nat.testBit_shiftLeft]
      rw [eq _ (by omega) _ (by omega)]
end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand

theorem cap_fit (x w : ℕ) : capWord x w < 2^w := by
  rw [cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthWindows
def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]
end PrimeFourthUniversal.Cross.Top

namespace PrimeFourthCover.Moving
abbrev Word := ℕ×ℕ
def Mem (v : Word) (q : ℕ) := v.1 ≤ q ∧ q < v.1+v.2
def inside (a b : Word) := decide (a.2=0 ∨ (b.1≤a.1 ∧ a.1+a.2≤b.1+b.2))
def meet (a b : Word) : Word := (max a.1 b.1,min (a.1+a.2) (b.1+b.2)-max a.1 b.1)
def translated (d : ℕ) (a : Word) : Word := (a.1+d,a.2)
def link (d : ℕ) (oldSpace oldWin newSpace newWin : Word) :=
  inside (translated d oldSpace) newSpace &&
  inside (meet (translated d oldSpace) newWin) (translated d oldWin)

private theorem inside_sound {a b : Word} (h : inside a b=true) {q : ℕ} (v : Mem a q) : Mem b q := by
  have test := of_decide_eq_true h
  unfold Mem at *
  omega
private theorem link_sound {d q : ℕ} {a w b v : Word} (h : link d a w b v=true)
    (src : Mem a q) : Mem b (q+d) ∧ (Mem v (q+d) → Mem w q) := by
  obtain ⟨whole,win⟩ := Bool.and_eq_true_iff.mp h
  have in_ : Mem (translated d a) (q+d) := by simp only [Mem,translated] at *;omega
  refine ⟨inside_sound whole in_,fun dst => ?_⟩
  have middle : Mem (meet (translated d a) v) (q+d) := by simp only [Mem,meet,translated] at *;omega
  have pre := inside_sound win middle
  simp only [Mem,translated] at *;omega
end PrimeFourthCover.Moving

namespace PrimeFourthUniversal.Cross.Project
def width (M c r : ℕ) := (c+(M-1)-r)/M
def previous (M d r : ℕ) := (r+M-d%M)%M
def shift (M d r : ℕ) := (d+previous M d r)/M
private theorem split {M d r : ℕ} (pos : 0<M) (rlt : r<M) :
    previous M d r<M ∧ d+previous M d r=M*shift M d r+r := by
  have h:=Nat.mod_lt d pos
  have id:=Nat.mod_add_div d M
  by_cases le : d%M≤r
  · have pre : previous M d r=r-d%M := by
      unfold previous
      rw [show r+M-d%M=(r-d%M)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have sum : d+previous M d r=r+M*(d/M) := by omega
    have sh : shift M d r=d/M := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩
  · have pre : previous M d r=r+M-d%M := Nat.mod_eq_of_lt (by omega)
    have sum : d+previous M d r=r+M*(d/M+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    have sh : shift M d r=d/M+1 := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩

theorem width_iff {M c r i : ℕ} (pos : 0<M) (rlt : r<M) : i < width M c r ↔ M*i+r<c := by
  change i < (c+(M-1)-r)/M ↔ _
  rw [show i < (c+(M-1)-r)/M ↔ i+1 ≤ (c+(M-1)-r)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
  omega
end PrimeFourthUniversal.Cross.Project

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthCover.Moving
abbrev Box := ℕ×ℕ
abbrev Layer := List Box
abbrev Edge := ℕ×ℕ×ℕ
abbrev Circuit := List Edge
def select (v : Layer) (j : ℕ) : Box := v[j]?.getD (0,0)
def val (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0
def test (b : Box) (q : ℕ) := decide (b.1≤q ∧ q<b.1+b.2)
def pull (b : Box) (x q : ℕ) := decide (b.1≤q) && x.testBit (q-b.1)
def Enc (state : List ℕ) (raw : ℕ→ℕ→Bool) (space win : Layer) :=
  ∀ j q,(raw j q=true → Mem (select space j) q) ∧
    pull (select win j) (val state j) q=(test (select win j) q && raw j q)
def gate (parent : ℕ→ℕ→Bool) (e : Edge) (q : ℕ) :=
  parent e.1 q || (decide (e.2.2≤q) && parent e.2.1 (q-e.2.2))
def rawNext (cs : Circuit) (parent : ℕ→ℕ→Bool) (j q : ℕ) :=
  (cs[j]?.map (fun e=>gate parent e q)).getD false
def read (target old : Box) (d x : ℕ) := Top.inject target.1 target.2 (old.1+d) x
private theorem source {a b w v : Box} {d q x : ℕ} {f : ℕ→Bool}
    (agree : ∀ i,(f i=true → Mem a i) ∧ pull w x i=(test w i && f i))
    (valid : link d a w b v=true) (inside : Mem v q) :
    (read v w d x).testBit (q-v.1)=(decide (d≤q) && f (q-d)) := by
  have bounds : v.1≤q ∧ q<v.1+v.2 := inside
  rw [read,PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),Nat.add_sub_of_le bounds.1]
  by_cases available : d≤q
  · have id : q-d+d=q := Nat.sub_add_cancel available
    have eq : (decide (w.1+d≤q) && x.testBit (q-(w.1+d)))=pull w x (q-d) := by
      simp only [pull,show w.1≤q-d ↔ w.1+d≤q by omega,show q-(w.1+d)=q-d-w.1 by omega]
    rw [eq,(agree _).2,decide_eq_true available,Bool.true_and]
    cases h : f (q-d)
    · simp
    · have hit:=((PrimeFourthCover.Moving.link_sound valid ((agree _).1 h)).2 (by rw [id];exact inside))
      simp [test,show w.1≤q-d ∧ q-d<w.1+w.2 from hit]
  · simp [available,show ¬w.1+d≤q by omega]

def hull (a b : Box) : Box :=
  if a.2=0 then b else if b.2=0 then a else (min a.1 b.1,max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
def backShift (d : ℕ) (w : Box) : Box := (w.1-d,w.1+w.2-d-(w.1-d))
def circuit (K M d : ℕ) : Circuit :=
  let size:=(K+1)*M
  (List.range size).map fun x =>
    (x,if x/M=0 then size else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
def root : Layer := [(0,1)]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthChunks PrimeFourthCover.Moving
def model (K M : ℕ) (ds : List ℕ) (j q : ℕ) :=
  if j<(K+1)*M then (whole ds (j/M)).testBit (M*q+j%M) else false

private theorem shift_bit {M d r : ℕ} (mp : 0<M) (rp : r<M) (y i : ℕ) :
    (y <<< d).testBit (M*i+r)=
      (decide (Project.shift M d r ≤ i) && y.testBit (M*(i-Project.shift M d r)+Project.previous M d r)) := by
  obtain ⟨lt_,eq⟩:=PrimeFourthUniversal.Cross.Project.split (d:=d) mp rp
  rw [Nat.testBit_shiftLeft]
  by_cases fits : Project.shift M d r ≤ i
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
    have mul : M*i=M*Project.shift M d r+M*z := by rw [hz,Nat.mul_add]
    simp [fits,show d≤M*i+r by omega,show i-Project.shift M d r=z by omega,show M*i+r-d=M*z+Project.previous M d r by omega]
  · have lower : i+1 ≤ Project.shift M d r := by omega
    have mul:=Nat.mul_le_mul_left M lower
    rw [Nat.mul_add,Nat.mul_one] at mul
    simp [fits,show ¬d≤M*i+r by omega]

theorem circuit_model (K M d : ℕ) (mp : 0<M) (ds : List ℕ) :
    rawNext (circuit K M d) (model K M ds)=model K M (d::ds) := by
  funext x i
  let n:=(K+1)*M
  by_cases in_ : x<n
  · have valid : x<(K+1)*M := in_
    have hr : x%M<M := Nat.mod_lt _ mp
    let j:=x/M
    let r:=x%M
    have jl : j<K+1 := (Nat.div_lt_iff_lt_mul mp).mpr in_
    have pre:= (PrimeFourthUniversal.Cross.Project.split (d:=d) mp hr).1
    change Project.previous M d r<M at pre
    have at_ : (circuit K M d)[x]?=some (x,if j=0 then n else (j-1)*M+Project.previous M d r,Project.shift M d r) := by
      simp [circuit,List.getElem?_range,in_,n,j,r] at *
    simp only [rawNext,at_,Option.map_some,Option.getD_some,gate]
    change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds _ (i-Project.shift M d r)))=_
    by_cases z : j=0
    · simp only [if_pos z,model,if_pos valid,show ¬n<(K+1)*M by exact Nat.lt_irrefl _,if_false,Bool.and_false,Bool.or_false]
      change (whole ds j).testBit (M*i+r)=(whole (d::ds) j).testBit (M*i+r)
      rw [z];rfl
    · let u:=(j-1)*M+Project.previous M d r
      have ch : u<n := by
        change (j-1)*M+Project.previous M d r<(K+1)*M
        have ord:=Nat.mul_le_mul_right M (show j≤K+1 by omega)
        have id : (j-1)*M+M=j*M := by rw [←Nat.succ_mul,show (j-1).succ=j from Nat.sub_add_cancel (Nat.pos_of_ne_zero z)]
        omega
      have div : u/M=j-1 := by dsimp [u];rw [Nat.add_comm,Nat.mul_comm (j-1),Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt pre,Nat.zero_add]
      have mod : u%M=Project.previous M d r := by simp [u,Nat.add_mod,Nat.mod_eq_of_lt pre]
      rw [if_neg z]
      change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds u (i-Project.shift M d r)))=model K M (d::ds) x i
      have cu : u<(K+1)*M := ch
      simp only [model,if_pos valid,if_pos cu,div,mod]
      change ((whole ds j).testBit (M*i+r) || decide (Project.shift M d r ≤ i) && (whole ds (j-1)).testBit (M*(i-Project.shift M d r)+Project.previous M d r))=
        (whole (d::ds) j).testBit (M*i+r)
      generalize h : j=t at *
      cases t with
      | zero => contradiction
      | succ t =>
        simp only [whole,Nat.add_one_sub_one,Nat.testBit_or]
        rw [shift_bit (d:=d) (r:=r) mp hr]
  · have off : (circuit K M d)[x]?=none := List.getElem?_eq_none (by simp [circuit];omega)
    simp [rawNext,off,model,in_,n] at *

theorem initial (K M : ℕ) (mp : 0<M) : Enc [1] (model K M []) root root := by
  have eq (x q : ℕ) : model K M [] x q=decide (x=0 ∧ q=0) := by
    apply Bool.eq_iff_iff.mpr
    by_cases valid : x<(K+1)*M
    · simp only [model,if_pos valid,whole,decide_eq_true_eq]
      by_cases zero : x/M=0
      · simp only [if_pos zero,Nat.testBit_one_eq_true_iff_self_eq_zero]
        have rep:=Nat.div_add_mod x M
        have nz:=Nat.ne_of_gt mp
        simp [zero] at rep
        constructor
        · intro e
          have mq : M*q=0 := by omega
          have qq:= (Nat.mul_eq_zero.mp mq).resolve_left nz
          exact ⟨by omega,qq⟩
        · rintro ⟨rfl,rfl⟩;simp
      · simp only [if_neg zero,Nat.zero_testBit,Bool.false_eq_true,false_iff,not_and]
        intro h;subst x;simp at zero
    · have x0 : x≠0 := by intro bad;subst x;exact valid (Nat.mul_pos (Nat.succ_pos _) mp)
      simp [model,valid,x0]
  intro j q
  rw [eq]
  cases j with
  | zero =>
    cases q with
    | zero => simp [select,root,Mem,pull,test,val]
    | succ q => simp [select,root,Mem,pull,test,val];apply Bool.eq_false_iff.mpr; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ j => simp [select,root,Mem,pull,test,val]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
private theorem floor_eq {M L t : ℕ} (mp : 0<M) (lt_ : t<M) :
    Project.width M L ((L+t)%M)=(L+t)/M := by
  let r:=(L+t)%M
  let a:=(L+t)/M
  have rp : r<M := Nat.mod_lt _ mp
  have decomp : r+M*a=L+t := Nat.mod_add_div _ _
  change Project.width M L r=a
  apply le_antisymm
  · by_contra! ne
    have z:=(Project.width_iff mp rp).mp ne
    omega
  · by_contra! ne
    have z : ¬M*(Project.width M L r)+r<L := by
      intro bad;exact Nat.lt_irrefl _ ((Project.width_iff mp rp).mpr bad)
    have e:=Nat.mul_le_mul_left M (show Project.width M L r+1≤a by exact ne)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide
def Describes (K M L R r w : ℕ) := ∀ i,w.testBit i =
    (decide (i<Project.width M R r-Project.width M L r) &&
    (whole FullCountInput.inputs.reverse K).testBit (M*(Project.width M L r+i)+r))

theorem fits {K M L R r w : ℕ} (s : Describes K M L R r w) : w < 2^(Project.width M R r-Project.width M L r) := by
  have eq : capWord w (Project.width M R r-Project.width M L r)=w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<Project.width M R r-Project.width M L r
    · simp [cap_bit,inside]
    · simp [cap_bit,inside,s i]
  rw [←eq]
  exact cap_fit _ _
end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthChunks PrimeFourthCover.Moving

def support (K d : ℕ) (s : Layer) : Layer :=
  let a:=s.toArray
  (List.range (K+1)).map fun j=>
    if j=0 then (a[j]?.getD (0,0)) else hull (a[j]?.getD (0,0)) (translated d (a[j-1]?.getD (0,0)))

def Bounds (K : ℕ) (ds : List ℕ) (s : Layer) :=
  ∀ j ≤ K,∀ q,(whole ds j).testBit q=true → Mem (select s j) q

private theorem in_hull {a b : Box} {i : ℕ} (h : Mem a i ∨ Mem b i) : Mem (hull a b) i := by
  by_cases za : a.2=0
  · rw [hull,if_pos za]
    rcases h with h|h
    · unfold Mem at h;omega
    · exact h
  by_cases zb : b.2=0
  · rw [hull,if_neg za,if_pos zb]
    rcases h with h|h
    · exact h
    · unfold Mem at h;omega
  · rw [hull,if_neg za,if_neg zb]
    change min a.1 b.1 ≤ i ∧ i < min a.1 b.1+(max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
    unfold Mem at h;omega

theorem root_bound (K : ℕ) : Bounds K [] root := by
  intro j _ q h
  cases j with
  | zero=>simp [whole,Nat.testBit_one_eq_true_iff_self_eq_zero] at h;subst q;change 0 ≤ 0 ∧ 0 < 1;decide
  | succ j=>simp [whole] at h

theorem progress {K : ℕ} {ds : List ℕ} {s : Layer} (d : ℕ) (bound : Bounds K ds s) : Bounds K (d::ds) (support K d s) := by
  intro j hj q h
  have member : j < K+1 := by omega
  simp only [select,support,List.getElem?_map,List.getElem?_range,member,decide_true,Option.map_some,Option.getD_some,
    List.getElem?_toArray,if_pos] 
  cases j with
  | zero=>
    simpa [select] using bound 0 (by omega) q h
  | succ j=>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    apply in_hull
    simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with left|⟨lo,right⟩
    · exact Or.inl (bound _ hj q left)
    · have z:=bound j (by omega) (q-d) right
      right
      change (select s j).1+d ≤ q ∧ q < (select s j).1+d+(select s j).2
      unfold Mem at z
      omega

def projection (M r : ℕ) (s : Box) : Box :=
  (Project.width M s.1 r,Project.width M (s.1+s.2) r-Project.width M s.1 r)

theorem project_bound {M r q : ℕ} {s : Box} (mp : 0 < M) (rp : r < M) (h : Mem s (M*q+r)) :
    Mem (projection M r s) q := by
  have top := (Project.width_iff mp rp).mpr h.2
  have bot : Project.width M s.1 r ≤ q := by
    by_contra! low
    exact (not_lt_of_ge h.1) ((Project.width_iff mp rp).mp low)
  unfold Mem projection
  omega
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

abbrev Meta := ℕ×Box
abbrev Item := Meta×ℕ
abbrev Note := Meta×ℕ×ℕ
def absent : Item := ((0,(0,0)),0)
def metaBox (M : ℕ) (s : Layer) (x : ℕ) : Box := projection M (x%M) (select s (x/M))
def Reliable (K M : ℕ) (ds : List ℕ) (v : Item) :=
  ∀ q,pull v.1.2 v.2 q=(test v.1.2 q && model K M ds v.1.1 q)
def Good (K M : ℕ) (ds : List ℕ) (st : List Item) := ∀ v∈st,Reliable K M ds v
def pick (st : List Item) (i : ℕ) : Item := ((absent::st).toArray[i]?).getD absent

theorem fallback (K M : ℕ) (ds : List ℕ) : Reliable K M ds absent := by
  intro q;simp [absent,pull,test]
theorem selected {K M : ℕ} {ds : List ℕ} {st : List Item} (h : Good K M ds st) (i : ℕ) :
    Reliable K M ds (pick st i) := by
  unfold pick
  rw [List.getElem?_toArray]
  cases eq : (absent::st)[i]? with
  | none=>exact fallback K M ds
  | some a=>
    have member:=List.mem_of_getElem? eq
    rcases List.mem_cons.mp member with rfl|mem
    · exact fallback K M ds
    · exact h _ mem

def permitted (d : ℕ) (span box target : Box) :=
  inside (meet (translated d span) target) (translated d box)

private theorem subset_self (s : Box) : inside s s=true := by simp [inside]

theorem correct_input {K M : ℕ} {ds : List ℕ} {s : Layer} (mp : 0 < M) (bound : Bounds K ds s)
    {x d : ℕ} {v : Item} (rel : Reliable K M ds v) (id : v.1.2.2=0 ∨ v.1.1=x)
    (empty : v.1.2.2=0 → v.2=0)
    {dst : Box} (pass : permitted d (metaBox M s x) v.1.2 dst=true)
    {q : ℕ} (inside_ : Mem dst q) :
    (read dst v.1.2 d v.2).testBit (q-dst.1) =
      (decide (d≤q) && model K M ds x (q-d)) := by
  apply PrimeFourthUniversal.Cross.Net.source (a:=metaBox M s x) (b:=translated d (metaBox M s x)) _ _ inside_
  · intro i
    constructor
    · intro hit
      by_cases good : x<(K+1)*M
      · have j : x/M≤K := by
          have h:=(Nat.div_lt_iff_lt_mul mp).mpr good
          omega
        apply project_bound mp (Nat.mod_lt _ mp)
        exact bound _ j _ (by simpa [model,good] using hit)
      · simp [model,good] at hit
    · rcases id with zero|fixed
      · simp [pull,test,zero,empty zero]
      · rw [←fixed];exact rel i
  · exact Bool.and_eq_true_iff.mpr ⟨subset_self _,pass⟩

def labelOK (v : Meta) (x : ℕ) := decide (v.2.2=0 ∨ v.1=x)
def edge (K M d x : ℕ) : Edge :=
  (x,if x/M=0 then (K+1)*M else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
theorem at_edge {K M d x : ℕ} (valid : x<(K+1)*M) : (circuit K M d)[x]?=some (edge K M d x) := by
  simp [circuit,edge,List.getElem?_range,valid]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

private theorem indexed {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (i : ℕ) :
    v.2.testBit i=(decide (i<v.1.2.2) && model K M ds v.1.1 (v.1.2.1+i)) := by
  simpa [pull,test] using h (v.1.2.1+i)
private theorem zero {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (em : v.1.2.2=0) :
    v.2=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [indexed h,em]

def allowed (K M d : ℕ) (s : Layer) (dest a b : Meta) :=
  let e:=edge K M d dest.1
  decide (dest.1<(K+1)*M) && labelOK a e.1 && labelOK b e.2.1 &&
    permitted 0 (metaBox M s e.1) a.2 dest.2 &&
    permitted e.2.2 (metaBox M s e.2.1) b.2 dest.2

def update (K M d : ℕ) (dst : Meta) (a b : Item) : Item :=
  let e:=edge K M d dst.1
  (dst,capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2)

theorem update_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {dst : Meta} {a b : Item}
    (mp : 0<M) (bound : Bounds K ds s) (ha : Reliable K M ds a) (hb : Reliable K M ds b)
    (ok : allowed K M d s dst a.1 b.1=true) : Reliable K M (d::ds) (update K M d dst a b) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,labelOK] at ok
  obtain ⟨⟨⟨⟨inside_,la⟩,lb⟩,pa⟩,pb⟩:=ok
  intro q
  let e:=edge K M d dst.1
  have eq:=congrFun (congrFun (circuit_model K M d mp ds) dst.1) q
  simp only [rawNext,at_edge inside_,Option.map_some,Option.getD_some,gate] at eq
  change pull dst.2 (capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2) q=_
  by_cases left : dst.2.1≤q
  · simp only [pull,decide_eq_true left,Bool.true_and,cap_bit,unionWord_eq,Nat.testBit_or]
    by_cases right : q<dst.2.1+dst.2.2
    · have mem : Mem dst.2 q:=⟨left,right⟩
      have l:=correct_input mp bound ha la (zero ha) pa mem
      have r:=correct_input mp bound hb lb (zero hb) pb mem
      simp only [Nat.zero_le,decide_true,Bool.true_and,Nat.sub_zero] at l
      change ( _ && decide (q-dst.2.1<dst.2.2))=(test dst.2 q && model K M (d::ds) dst.1 q)
      rw [l,r,decide_eq_true (show q-dst.2.1<dst.2.2 by omega),Bool.and_true,show test dst.2 q=true from decide_eq_true ⟨left,right⟩,Bool.true_and,←eq]
    · have out : ¬q-dst.2.1<dst.2.2 := by omega
      simp [test,out,right,update]
  · simp [pull,test,left,update]

def previous (st : List Item) := (absent::st).toArray
def valueAt (st : Array Item) (j : ℕ) := st[j]?.getD absent
def execute (K M d : ℕ) (st : List Item) (ops : List Note) :=
  let a:=previous st
  ops.map fun z=>update K M d z.1 (valueAt a z.2.1) (valueAt a z.2.2)

def checkNotes (K M d : ℕ) (s : Layer) (old : List Meta) (ops : List Note) :=
  let a:=(absent.1::old).toArray
  ops.all fun z=>allowed K M d s z.1 (a[z.2.1]?.getD absent.1) (a[z.2.2]?.getD absent.1)

private theorem correspondence (st : List Item) (i : ℕ) :
    (pick st i).1=((absent.1::st.map Prod.fst).toArray[i]?.getD absent.1) := by
  simp only [pick,List.getElem?_toArray]
  rw [←List.map_cons (f:=Prod.fst),List.getElem?_map]
  cases (absent::st)[i]? <;> rfl

theorem new_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {st : List Item} {ops : List Note}
    (mp : 0<M) (bound : Bounds K ds s) (before : Good K M ds st)
    (ok : checkNotes K M d s (st.map Prod.fst) ops=true) : Good K M (d::ds) (execute K M d st ops) := by
  intro v mem
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp mem
  have ck:=List.all_eq_true.mp ok _ zm
  change allowed K M d s z.1 _ _=true at ck
  rw [←correspondence,←correspondence] at ck
  exact update_good mp bound (selected before _) (selected before _) ck

theorem output_meta (K M d : ℕ) (st : List Item) (ops : List Note) :
    (execute K M d st ops).map Prod.fst=ops.map Prod.fst := by simp [execute,update,List.map_map,Function.comp_def]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks
abbrev Round := ℕ×List Note

def start : List Item := [((0,(0,1)),1)]
def eval (K M : ℕ) : List Round → List Item → List Item
  | [],st=>st
  | (d,ops)::ds,st=>eval K M ds (execute K M d st ops)

def audit (K M : ℕ) : List Round → Layer → List Meta → Bool
  | [],_,_=>true
  | (d,ops)::ds,s,old=>checkNotes K M d s old ops && audit K M ds (support K d s) (ops.map Prod.fst)

theorem audit_sound {K M : ℕ} (mp : 0<M) (xs : List Round) {s : Layer} {ds : List ℕ} {st : List Item}
    (h : Bounds K ds s) (g : Good K M ds st) (ok : audit K M xs s (st.map Prod.fst)=true) :
    Good K M ((xs.map Prod.fst).reverse++ds) (eval K M xs st) := by
  induction xs generalizing s ds st with
  | nil=>simpa [eval] using g
  | cons u us ih=>
    obtain ⟨d,ops⟩:=u
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    have rest:=ih (progress d h) (new_good mp h g a) (by rwa [output_meta])
    simpa [eval,List.reverse_cons,List.append_assoc] using rest

private theorem initial_good (K M : ℕ) (mp : 0<M) : Good K M [] start := by
  intro v hv
  simp only [start,List.mem_singleton] at hv
  subst v
  intro q
  exact (initial K M mp 0 q).2

def result (K M : ℕ) (xs : List Round) : Item := (eval K M xs start).headD absent

private theorem final_good {K M : ℕ} (mp : 0<M) (xs : List Round) (ok : audit K M xs root (start.map Prod.fst)=true) :
    Reliable K M (xs.map Prod.fst).reverse (result K M xs) := by
  have all:=audit_sound mp xs (root_bound K) (initial_good K M mp) ok
  rw [List.append_nil] at all
  unfold result
  cases e : eval K M xs start with
  | nil=>exact fallback _ _ _
  | cons a as=>exact all a (by simp [e])

def lastMeta : List Round → Meta
  | []=>((0,(0,1)):Meta)
  | xs=>((xs.getLast?.map Prod.snd).getD []).head?.map Prod.fst |>.getD absent.1

theorem meta_end {K M : ℕ} (xs : List Round) (st : List Item) :
    (eval K M xs st).map Prod.fst =
      (xs.getLast?.map (fun u=>(u.2.map Prod.fst))).getD (st.map Prod.fst) := by
  induction xs generalizing st with
  | nil=>rfl
  | cons u us ih=>
    rcases u with ⟨d,ops⟩
    simp only [eval,ih,output_meta]
    cases us <;> rfl

private theorem head_meta (st : List Item) : (st.headD absent).1=(st.map Prod.fst).headD absent.1 := by cases st <;> rfl

theorem read_result {K M L R r : ℕ} {xs : List Round} (mp : 0<M) (rp : r<M)
    (weights : xs.map Prod.fst=FullCountInput.inputs)
    (ok : audit K M xs root (start.map Prod.fst)=true)
    (tail : ((xs.getLast?.map (fun u=>u.2.map Prod.fst)).getD (start.map Prod.fst)).headD absent.1 =
      (K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r))) :
    Segment.Describes K M L R r (result K M xs).2 := by
  have good:=final_good mp xs ok
  have m : (result K M xs).1=(K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r)) := by
    rw [result,head_meta,meta_end,tail]
  rw [weights] at good
  intro i
  let off:=Project.width M L r
  have e:=good (off+i)
  simp only [m] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  simpa [pull,test,off,model,idx,dv,md] using e
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Segment
open Finset PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide PrimeFourthChunks PrimeFourthBand
open scoped Classical

theorem card_model {w len : ℕ} {P : ℕ→Prop} (fit : w<2^len) (size : len<4294967295)
    (matches_ : ∀ i<len,w.testBit i=true ↔ P i) :
    ((range len).filter P).card=ones len w := by
  have eq : (range len).filter P=bits w := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,mem_bits]
    constructor
    · rintro ⟨hi,h⟩;exact (matches_ i hi).mpr h
    · intro lit
      have inside_ : i<len := by
        by_contra! out
        have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
        rw [zero] at lit
        contradiction
      exact ⟨inside_,(matches_ i inside_).mp lit⟩
  rw [eq,card_bits,ones_eq _ _ fit size]

theorem pair_rep {Q j k r : ℕ} (lt : r<240) (lim : 240*Q+r≤340250525752)
    (opts : options r=[(j,0),(k,0)]) :
    OMA.S_oeis_a121571.Rep (240*Q+r) ↔
      (whole FullCountInput.inputs.reverse j).testBit Q=true ∨ (whole FullCountInput.inputs.reverse k).testBit Q=true := by
  rw [option_whole lt lim,opts,FullCountInput.same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,yes⟩
    · exact Or.inl (by simpa using yes)
    · exact Or.inr (by simpa using yes)
  · rintro (yes|yes)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using yes⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using yes⟩

theorem class_count {L R M t j k r a b len : ℕ} (mp : 0<M) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (lenEq : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=len)
    (bounds : ∀ i<len,240*(L+(M*i+t))+r≤340250525752) (rp : r<240)
    (opts : options r=[(j,0),(k,0)]) (size : len<4294967295) :
    ((range len).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(L+(M*i+t))+r))).card=ones len (unionWord a b) := by
  have fit : unionWord a b<2^len := by
    rw [unionWord_eq,←lenEq];exact Nat.or_lt_two_pow (fits sa) (fits sb)
  apply card_model fit size
  intro i hi
  have hz:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
  have value:=Nat.mod_add_div (L+t) M
  have id : M*(Project.width M L ((L+t)%M)+i)+(L+t)%M=L+(M*i+t) := by rw [Nat.mul_add,hz];omega
  rw [unionWord_eq,Nat.testBit_or,sa i,sb i,lenEq,decide_eq_true hi,Bool.true_and,id,Bool.or_eq_true,pair_rep rp (bounds i hi) opts]
  simp

end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, s => (s % 128, s >>> 8)
  | n+1, s =>
    if s % 256 < 128 then (s % 128,s >>> 8) else
      let v := readVar n (s >>> 8)
      (s % 128 + 128*v.1,v.2)

private def deltaField (format s old : ℕ) : ℕ × ℕ :=
  let code := format % 256
  let v := if code < 64 then (s % (2^code),s >>> code)
    else if code = 64 then readVar 5 s
    else if s%2 = 0 then (format / 256,s >>> 1)
    else let w := code-65; ((s >>> 1) % (2^w),s >>> (w+1))
  (if v.1%2=0 then old+v.1/2 else old-(v.1/2+1),v.2)

private def unpackFrom (a b c d e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Note
  | 0,_,_,_,_,_,_ => []
  | n+1,s,x,lo,len,l,r =>
    let X := deltaField a s x
    let A := deltaField b X.2 lo
    let B := deltaField c A.2 len
    let I := deltaField d B.2 l
    let J := deltaField e I.2 r
    ((X.1,(A.1,B.1)),I.1,J.1) :: unpackFrom a b c d e n J.2 X.1 A.1 B.1 I.1 J.1

def unpackNotes (n a b c d e s : ℕ) : List Note := unpackFrom a b c d e n s 0 0 0 0 0

end PrimeFourthUniversal.Cross.Net.Local
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card=6675041

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card=6628461

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card=6646449

private theorem add_counts {v3 v4 v5 : ℕ} (p3 : v3=6675041) (p4 : v4=6628461) (p5 : v5=6646449) : v3+v4+v5=19949951 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  exact add_counts (v3:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card) (v4:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card) (v5:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q3x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q3x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q3x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec13e8a19228205045e081411aee1b2000143000000001830500108ba8281
private def o6q3x3 : List Note := unpackNotes 36 582 70 71 583 582 0x2004560435831b4286010481090104810de7393a4005e000009050c900000544590201818050c080200802008020080200802ca2ea08281
private def o6q3x4 : List Note := unpackNotes 42 582 71 72 584 582 0x800824040c9008240436d8f57e2002b0180014180482404837914800bc000180240a0c90000054b264080603005060401004010040100401004015085d410281
private def o6q3x5 : List Note := unpackNotes 44 582 72 73 584 582 0x10ad3a4ea61000900c90120db447710000ac0028180482401848379124a40002f00003090140c90000064951902008060180080200802008020080200ac20ba820281
private def o6q3x6 : List Note := unpackNotes 44 582 72 74 579 582 0x2a20ea61000900a06480906da00dc40002b0005030090480900637910a520001780004806480000325546408020180600200802008020080200802e14175040281
private def o6q3x7 : List Note := unpackNotes 44 582 72 75 579 581 0x32077530800005032400031a03d710000000140c0001890341a145290000030000240140c90000049ba8c82010080281820100804020100804060061274175080281
private def o6q3x8 : List Note := unpackNotes 44 582 72 76 579 582 0x2a54c20012005032404800c6da0fd710000ac000503009001890120de46d2520000032f00009002819200000c9234640802018060020080200802008020080295d05d4100281
private def o6q3x9 : List Note := unpackNotes 44 582 72 76 579 582 0x54183530800480140c90120031b68c85c40002b000140c0240062404837923e9480005e00012019200000ca5446408020180600200802008020080200802e2105d4100281
private def o6q3x10 : List Note := unpackNotes 44 582 72 77 579 582 0x150b96a61000900140c90120018db4435710015800002818048240480063792504a4005e00000030900140c90000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q3x11 : List Note := unpackNotes 44 582 72 77 579 581 0x321fcd4c200000503240000c688f9710000000050300030090341a3814a400006000002400503240000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q3x12 : List Note := unpackNotes 44 582 72 78 579 581 0xc88bda9840000600028192003436f5c40000300000050300090341a21f25200000001200140c90000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q3x13 : List Note := unpackNotes 44 582 72 78 579 582 0xc546c2d4c20006009000a06480906da42d5c4000032b00000281804824048379309a5200001978000024002819200000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q3x14 : List Note := unpackNotes 44 582 72 79 579 582 0x15107da98400060090005032404836d18057100158000180482404837927612900178000006009000503240000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q3x15 : List Note := unpackNotes 44 582 72 79 579 582 0x31517cda984002400140c9000184836d2719710000ac0000a060120900018483793c8d290000bc000003090005032400001945451902008060180080200802008020080200b27282ea0800281
private def o6q3x16 : List Note := unpackNotes 44 582 72 79 579 582 0x1526dda984002400140c9012000636d3c45710015800000a06012090001848379453529001780000003090005032400001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q3x17 : List Note := unpackNotes 44 582 72 80 579 581 0xc8f026a6100000050324000300d113b5c400000000281800030090341a3264948000018000009000281920000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q3x18 : List Note := unpackNotes 44 582 72 80 579 581 0xcc912d6a610000060000a064800d19205c400000c00000050300090341a3f8e94800000004800140c9000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q3x19 : List Note := unpackNotes 44 582 72 80 579 581 0x193222d4c2000000a064800d1fb55c400000000281800481a00031a470a94800000004800140c90000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q3x20 : List Note := unpackNotes 44 582 72 81 579 582 0x151fa76a610009000140c90120db48dcd710000000cac000028180482404837930bb4a400000032f00009000140c90000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q3x21 : List Note := unpackNotes 44 582 72 81 579 582 0x1523656a6100000309000140c90120db4c2a571001580000028180001848240483793b624a4005e0000000309000140c900000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q3x22 : List Note := unpackNotes 44 582 72 82 579 582 0x15184d3530800480005032404800031b68ed41710000ac0000140c0241202400018de49d0a9480005e0000003090000a06480000326ed2464080201806002008020080200802008028247417504000281
private def o6q3x23 : List Note := unpackNotes 44 582 72 82 579 581 0xc8ed05a98400000050324000006344e735c4000000000a06000030090341a37672520000000c000090000a064800002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q3x24 : List Note := unpackNotes 44 582 72 82 579 582 0x1527323530800480005032404800031b69baf1710000ac0000140c0240001890120de5048094800000032f000090000a06480000328ce546408020180600200802008020080200802a41b417504000281
private def o6q3x25 : List Note := unpackNotes 44 582 72 82 579 581 0x326ead6a6100001920034822e5c4000000180000050300090341a4670a520000000c000090000a0648000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q3x26 : List Note := unpackNotes 44 582 72 82 579 582 0x55043ed4c2000003090000a06480906da8ccf5c400560000005030000184824048379520a2520000019780000240002819200000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q3x27 : List Note := unpackNotes 44 582 72 83 579 582 0x1523301a9840024000140c90120000636d29009710000ac00000a0600001848240483792c2c9290000bc000000309000050324000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q3x28 : List Note := unpackNotes 44 582 72 83 579 581 0x3251f9b53080000060000140c9001a2c28171000000000140c000030090341a330692900000003000024000140c9000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q3x29 : List Note := unpackNotes 44 582 72 83 579 582 0x3152c249a9840024000140c90000184836d330217100158000000a060000184824048379516ad2900000065e0000090000503240000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q3x30 : List Note := unpackNotes 44 582 72 83 579 582 0x1532fe5a9840024000140c90000184836d51665710015800018048240483795c2b9290017800000060090000503240000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q3x31 : List Note := unpackNotes 44 582 72 84 579 582 0x1528b14d4c2001201920241b69709c5c40056000000140c02400006240483793720894800bc000000180240000a064800002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q3x32 : List Note := unpackNotes 44 582 72 84 579 581 0xc9708e6a61000019200346e3c9710000000300090341a3a6ae94800000180000090000281920000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q3x33 : List Note := unpackNotes 44 582 72 84 579 581 0xc9b8e46a6100000c000000a064800d1d3455c4000000c000000050300090341a4d21c948000000048000140c900000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q3x34 : List Note := unpackNotes 44 582 72 84 579 582 0x54e99bb5308000060090000281920241b6a68fd5c4000000cac000000281804824048379515ba9480000019780000240000a064800002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q3x35 : List Note := unpackNotes 44 582 72 84 579 582 0x3154d1ded4c2000000c240000a06480906daa2b2d710000ac0000050300000612090120de57c5325200017800000030900002819200000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q3x36 : List Note := unpackNotes 44 582 72 85 579 582 0x31528abd6a6100090000140c9000006120db4be251710015800000028180482400001848379373c54a4005e000000003090000140c90000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q3x37 : List Note := unpackNotes 44 582 72 85 579 582 0x152f8856a6100090000140c90120db4dcec9710000ac00000281804824048000063793cdc54a40002f00000003090000140c90000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q3x38 : List Note := unpackNotes 44 582 72 85 579 581 0x326e748d4c2000000050324000000c68f36cd7100000000005030000030090341a461714a400000003000024000050324000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q3x39 : List Note := unpackNotes 44 582 72 85 579 582 0x153cda46a6100090000140c9000006120db51857d7100158000000281800001848240483795054e4a400000065e0000090000140c900000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q3x40 : List Note := unpackNotes 44 582 72 85 579 582 0x15461506a6100090000140c9012000018db5414f1710000ac000002818000018482404837953fb84a40002f00000003090000140c90000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q3x41 : List Note := unpackNotes 44 582 72 85 579 582 0x155052d6a6100090000140c9012000018db54fe99710000ac0000028180482404800006379682364a40002f0000900c90000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q3x42 : List Note := unpackNotes 44 582 72 85 579 582 0x1553f976a6100090000140c90120db5a088d7100158000000281804824048000063796c91b4a4005e000000003090000140c90000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q3x43 : List Note := unpackNotes 44 582 72 86 579 582 0xa9a0855a98400240000281920241b69b2421710000ac00000140c02412024000018de4ebb509480005e000000030900000a06480000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q3x44 : List Note := unpackNotes 44 582 72 86 579 582 0x2a6c8fa6a61000900000a06480906da75d955c40002b000000503009048090000063793d5b42520001780004806480000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q3x45 : List Note := unpackNotes 44 582 72 86 579 582 0x2a75d876a61000900000a06480906da7ab555c400560000000503009048090000063794d8cb252002f000000000c2400002819200000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q3x46 : List Note := unpackNotes 44 582 72 86 579 581 0xc9ead1da9840000000503240000006349b1845c40000000000a060000030090341a60c11a520000001800000900000a06480000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q3x47 : List Note := unpackNotes 44 582 72 86 579 581 0xca6c5d5a984000000600000281920034c18115c400000030000000050300090341a67e2a2520000000120000140c9000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q3x48 : List Note := unpackNotes 44 582 72 86 579 581 0x6583004d4c20000000281920034cfc425c40000000000a060012068000031a6b9862520000000120000140c9000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q3x49 : List Note := unpackNotes 44 582 72 87 579 582 0x54cfc346a610009000005032404836d35cbe9710000000656000000028180482404837939a7f529000000065e00000900000503240000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q3x50 : List Note := unpackNotes 44 582 72 87 579 582 0x1535cbb1a984000006009000005032404836d39a7ad710015800018048240483793fd40d290017800000006009000005032400001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q3x51 : List Note := unpackNotes 44 582 72 87 579 582 0x31539a775a98400240000140c900000184836d3fd3c5710000ac000000a060120900000184837941fde9290000bc000000030900000503240000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q3x52 : List Note := unpackNotes 44 582 72 87 579 582 0x54ff4e26a610009000005032404836d41fd9d710000ac000000a06012090120000063794da54d290000bc00024032400001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q3x53 : List Note := unpackNotes 44 582 72 87 579 582 0x5507f596a610009000005032404836d4da50171001580000000a060120901200000637955572d29001780000000030900000503240000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q3x54 : List Note := unpackNotes 44 582 72 87 579 582 0x55369326a610009000005032404836d5556e1710000ac000000a06012090120000063795d97f5290000bc00000003090000050324000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q3x55 : List Note := unpackNotes 44 582 72 87 579 582 0x55555aa6a610009000005032404836d5d97a971001580000000a0601209000001848379666e65290017800000000309000005032400001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q3x56 : List Note := unpackNotes 44 582 72 87 579 581 0x32bb2ee3530800000005032400000601a666e1d710000000000140c0000030090341a6982fd290000000600000240000140c9000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q3x57 : List Note := unpackNotes 44 582 72 87 579 582 0x15666de1a98400240000140c901200000636d6982b5710000ac000000a0600000184824048379732bbd290000000032f00009000005032400001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q3x58 : List Note := unpackNotes 45 582 90 90 584 582 0x4d6cb0283b2c0a0d9a6d3bdd23472c0a62aa0012000001400000324000000c241b68732b7500001c40056000000005000000c000000612090120de43cfc028000052002f0000000000c2400000280000064800002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q3x59 : List Note := unpackNotes 45 582 90 90 579 581 0x30960507658141b36a793a37e5814c55400000006000000280000064800d079f7bd00001c400000000000a0000018000000c0240d0683ebd408000052000000018000009000000a000001920000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q3x60 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36a778725e5814c55400000006000000280000064800d07d7a3900001c4000000030000000005000000c00240d068481694800005200000001200000140000032400000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q3x61 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9b53b5343f2c0a62aa00000000280000064800d0902ce100001c400000000000a000001800481a000000c6856e2b4800005200000001200000140000032400000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q3x62 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36a71f9dce5814c554000000005000000c9000000018d0adc52100001c400000000000a000001800481a000000c685b80ca800005200000001200000140000032400000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q3x63 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a69aa4f37960531550009000000a000001920241b68b7014d00001c4000000032b0000000028000006012090120de45de13280000520000000197800002400000280000064800002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q3x64 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9b534226172c0a62aa00000000280000064800d0bbc21d00001c4000000030000000005000000c00240d06862c57c8000052000000018000009000000a000001920000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q3x65 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd34ce291bcb0298aa800000180240000028000006480906da3162ac400007100158000000006012090120de475690e80000520000000197800002400000280000064800002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q3x66 : List Note := unpackNotes 45 582 90 90 579 582 0x184a58141d960506cd34c944d1cb0298aa80048000005000000c900000030906da3ab47540000710000ac000000140000030000001848240483791f8a19a00001480005e00000000309000000a0000019200000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q3x67 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34d2da85072c0a62aa00120000014000003240480000031b68fc508500001c40002b00000005000000c024120240000018de48dcfd68000052000178000480000019200000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q3x68 : List Note := unpackNotes 45 582 90 90 579 581 0x960506658141b36a56f0f3e5814c554000000005000000c9000000018d11b9f6500001c400000000000a000001800000006240d068911c148000052000000000c00009000000a0000019200000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q3x69 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd349e3a79cb0298aa80048000005000000c9012000000c6da488df840000710000ac0000001400000300900000062404837925f829a00001480000000032f00009000000a0000019200000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q3x70 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34d26bb8ef2c0a62aa00120000014000003240480000031b692fc10500001c40056000000005000000c000000612090120de4a278428000052002f0000000000c2400000280000064800002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q3x71 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd349429a9cb0298aa80048000005000000c9012000000c6da513c0f40000710000ac000000140000030090480900000063792c5c5ba00001480005e00000000309000000a0000019200000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q3x72 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a6913241b960531550009000000a000001920241b6962e29100001c40056000000005000000c024120000006120de4bd55ae8000052002f0000000000c2400000280000064800002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q3x73 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36a3d4c70e5814c554000000005000000c9000000300d17aab1500001c400000000000a0000018000000c0240d068c9d0708000052000000018000009000000a00000192000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q3x74 : List Note := unpackNotes 45 582 90 90 579 582 0x4a581419960506cd346eb49fcb0298aa80048000005000000c900000030906da64e826400007100158000000006012090120de4d2784c80000520000000197800002400000280000064800002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q3x75 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd346239dfcb0298aa80048000005000000c900000030906da693c1440000710000ac0000001400000300000018482404837937fe32200001480005e00000000309000000a0000019200000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q3x76 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b34d16648072c0a62aa0012000001400000324000000c241b69bff14900001c40056000000005000000c024120000006120de4f2f8f28000052002f0000000000c2400000280000064800002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q3x77 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb0283669a2608c3e5814c55400240000028000006480906da797c6640000710000ac000000140000030090480900000063793f3a7ba00001480005e00000000309000000a0000019200000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q3x78 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36a1c88aee5814c554000000005000000c9000000018d1f9d39500001c400000000000a0000018000000c0240d06911b5608000052000000000c00009000000a000001920000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q3x79 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd342f2061cb0298aa80048000005000000c9012000000c6da88da9e40000710000ac000000140000030090000006240483794b5e65200001480000000032f00009000000a0000019200000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q3x80 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34d06953bf2c0a62aa00120000014000003240480000031b6a5af2e100001c40056000000005000000c000000612090120de53345b88000052002f0000000000c2400000280000064800002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q3x81 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd34016f44cb0298aa80048000005000000c9012000000c6da99a2ca40000710000ac00000014000003009048090000006379546183a00001480005e00000000309000000a0000019200000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q3x82 : List Note := unpackNotes 45 582 90 90 579 581 0x960506658141b36a039db565814c554000000005000000c9000000018d2a30bd500001c400000000000a0000018000000c0240d06957d5148000052000000000c00009000000a000001920000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q3x83 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34d095eefb2c0a62aa0012000001400000324000000c241b6aafa9e100001c40056000000005000000c000000612090120de56b4a3280000520000000197800002400000280000064800002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q3x84 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd342bcac4cb0298aa80048000005000000c9012000000c6dab5a50740000710000ac000000140000030000001848240483795e2d9a200001480005e00000000309000000a0000019200000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q3x85 : List Note := unpackNotes 44 582 90 90 580 582 0x94b0283b2c0a0d9a687e7fc5960531550009000000a000001920000006120db578b64480000e2002b183a252060e8938000000a000001804824000000c241bcb1b145900000a4005e4a6dcf4129b73b000000006120000014000003240000156aa8dea00000c8100c00000182edc6d2000001812edc6c602008020efb8b4041df715808020080260b6e14065f0b04100000175
private def o6q3x86 : List Note := unpackNotes 44 582 90 90 579 581 0x30960507658141b36a26560d65814c554000000005000000c9000000300d31b141100001c400094db9e82536e760000002800000600000030090341a6aa8dca0000148000000060bb71b282edc6c60009000000a00000192000060b6e141f0b02d0000064100805601ff680000060ac03fe702011685f32043469518139390f204d02c27810e99a360402824b5240979cd4500000175
private def o6q3x87 : List Note := unpackNotes 43 582 90 90 580 581 0x612c0a0ecb028366d4617fdecb0298aa80000000c0000005000000c9001a6aa8d3a0000388000000060bb71b282edc6c600000028000006001206982db851a3e1603a0000148002c03fe90b00ff9c005a17cc892c1ebb200000192340b09e03a668d802092d490c4915c4000019046a5c23810e69582065cc1a1d000000c90824998f02681613c08d35d5f02a315c74094871d3025ad06bc083cd3f702cf1d754085f582500000175
private def o6q3x88 : List Note := unpackNotes 38 582 90 91 580 582 0x24960506658141b34d0fd32499605315500000000c2400000140000032404836d3e8587900001c4074cd1b002092d492b2092d4b0000000a0000018048240490a92b68dd4c723f6400002905ad06bc01e69fb833c75d52b1aaa2c701a9708e01cd2b040e60d0e800000648092663c0d02c2780d35d5f0518ae3a2a8b1db2200000c8116b41af0103cd3f701934f011a0000019a0c92d0d8f120e8275c671a0869aeaf80ca808afd00000179
private def o6q3x89 : List Note := unpackNotes 33 582 90 92 581 582 0x612258141d960506cd34236ee132c0a62aa00824b524244125a8e000001920241b69304b45400007101a6babe0518ae3a565eebb2908a26eab003cd3f3000000c19e3aea8489fd6c3c480e69582121a780891b28c723f6400002901a6babe0518ae3a2e91cf3c571201e69fb8a8cf1d7543c329ea8e00000192881cd2b042c340b09e1a1f5cdb5010ced0b280879a4f94000019020d35d5f01880b214e80000072829115494d0000017d
private def o6q3x90 : List Note := unpackNotes 30 583 90 26 581 582 0x492c0a0c960506c69a4d231825814c52a0d35d5e0a315c704959d9bf000000c480f34fd8485e8d620da5f55b8200000e213b5b6303eb9b6829f4e382775bc68a034d75680000061462b8e039e78ac24079a7ec2469e02206c2c0d22c0000029064ed6d8c0fae6da0b138b2ee120d35d5e12518ae38043935a3800000624103cd3f602293527004149d130082b7ca2018a3ec26c00000ce9
private def o6q3x91 : List Note := unpackNotes 30 583 93 28 583 582 0x23de941ddb70cec5329401e69fb018a977012c0a0d8d542df468425814c52a034d75780a315c70073cf148000000c4803cd3f601a780881a181a446000001c409dadb1807d736d128a7d38e07c6774f5e00d35d5a0000003028c571c00e4d6921200f34fd8683e62d90342684aae00000148109dadb18083eb9b680404e4d2a12081a6babc0428c571c0204ca0270000001890403cd3f60206864fb010149d13008914addd8000000ced
private def o6q3x92 : List Note := unpackNotes 25 583 64 28 580 582 0x1a9a324f561cee2cc4a0a315c7000901300f304d84a468d342df4684136129c4540fae6da00053e9c70002474aacba02241462b8e0012090d545001b48c0d2230e00149d130002540984004726b4235600240fae6dc014229f4e38002e330237d00120a315c700090358512800d344d0955c2804052744c000642435514006820fae6da000320d614460234190ddc69200120c807c13a0671
private def o6q3x93 : List Note := unpackNotes 22 583 64 28 580 582 0x1a957e04161cee2cc4a07d736d000901300f304d84a468d345192954136129c4540293a260004a81308000d6846a404481f5cdb40024121aa8a0036523a02911c0301548838001825cd0002e28864f700120149d14009512a04c2000f1726f64800903eb9b68000358512800d274c7683d850a820293a26000206b0a23011a0c85102290679
private def o6q3x94 : List Note := unpackNotes 19 584 93 28 581 581 0x452afc08386762992503eb9b68026cd3204b028361b110bb0e409605314540293a260254098402e4dec700000018481f5cdb400d6144a0d88f641c8000000e2080aa441c0860973405884cc854120149d140000000c912a04c20315f89d48240fae6da020390ed60686247d7c98000003d9d
private def o6q3x95 : List Note := unpackNotes 19 584 93 28 579 68 0x1a886338dc33b14c92a80a4e898904d9a640960506c374679b35425814c515501548838a1825cd014426642600000030950149d131206b0a2506e961a150000000e202ca5d1404ba468806fd9b9c1201548828000000c0c12e6800f6b37a8240293a2600390ed606847d7c98000003d9d
private def o6q3x96 : List Note := unpackNotes 19 584 93 28 579 69 0x4510c671b867629925280a4e89828303ffa04b028361b118b87450960531454a02a91070a1825cd00a1ed66f300000018494052744c140721dac0d292f2849000000e202ca5d1404ba468806666f1c1201548828000000c0c12e6800a4a6fc8240293a260065747c068290e914000003d9d
private def o6q3x97 : List Note := unpackNotes 17 584 64 28 580 581 0x1144319c6b0e77166128052744c000594639026c25234362272f58e09b094e21500aa441c000c12e680001494df7010900a4e89800032ba3e000687d8450470082ca5d1400109748d100020f582cb0009080aa44140419065747c000d080a4e89800190dd6a641ea9
private def o6q3x98 : List Note := unpackNotes 15 584 64 28 580 580 0x1a832685f61cee2cc2500aa441c01216518e409b0948d0dd1a7637d04d84a710a81652e8a0004ba46880007ac16480848055220e000195d1f000366505572a0e024640e43b58003441652e86021032ba3e0006880aa441c0020dd6a641ea9
private def o6q3x99 : List Note := unpackNotes 12 584 64 28 580 4 0xc832685f61cee2cc25209748d10010017ec741361291a1a834ec6fa09b094e215a05345b2000031083fc0051542ae78084b04ba46880020f3ae2d000d2944e6b7e38150904d22c70111090b2d95c1ead
private def o6q3x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1af54c442c39dc5984a50a68b64002402fd8e826c2523436a8933c54136129c42a033ba72000400ef000072204f910109485345b200061e75c5a001a599129de86c4a02ad31e1ead
private def o6q3x101 : List Note := unpackNotes 10 584 93 27 580 69 0x45ea988870cec5324a50a68b640a070b7c0258141b0d4a0e9c42096053145406774e40400ef0018f9f4f58000000c24a14d16c801d952541a9814c5a800000a9d1
private def o6q3x102 : List Note := unpackNotes 10 584 93 27 579 69 0x8bd53110e19d8a6494a14d16c8142d6d5e04b028361a539fdeec12c0a628a80cee9c80801de001769053000000184829a2d9002250b08346b6ac1000000a9d1
private def o6q3x103 : List Note := unpackNotes 10 584 93 27 579 68 0xd737912fc33b14c92a819dd391216b6af0258141b0dd47bb35412c0a628a80d5240c046b5670103bf6100000018480cee9c802250b08346b6ac1000000a9d1
private def o6q3x104 : List Note := unpackNotes 10 584 93 27 579 69 0x8b9bc897e19d8a6494a06774e41439da2b04b028361a544a002012c0a628a80d5240c046b56700d20c2d00000018480cee9c803614420344f1b1dc00000a9d1
private def o6q3x105 : List Note := unpackNotes 9 584 64 27 580 69 0x8b9bc897b0e7716612940cee9c8005198329209b0948d0d29cc9b1d04d84a710a80d5240c0008d6ace000085091c042406774e4004a34378c54dd
private def o6q3x106 : List Note := unpackNotes 9 584 64 27 579 68 0x1ad9d1b72c39dc5984aa06a9206009198329209b0948d0d954f17ea09b094e2150c1139e800048ceb000023e097008480d5240c00234378c54dd
private def o6q3x107 : List Note := unpackNotes 9 584 64 27 579 68 0x1ad9d1b72c39dc5984aa048ceb000913e823609b0948d0d554f17ea09b094e2150943b7080015304100004b84ee808480919d60001da873054dd
private def o6q3x108 : List Note := unpackNotes 8 584 64 27 580 68 0x35606bdfd873b8b309544a1db8401227d046c1361291a1b335cdfd0826c2538864146b8620005aea2e008484a1db84001da873054dd
private def o6q3x109 : List Note := unpackNotes 8 584 64 27 579 68 0x4ac0d7bfb0e7716612a851ae1880242e59e1826c252343557e267c826c253886407d66da00019f78b8084828d70c4001556c8054dd
private def o6q3x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5e9
private def o6q3x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452e9
private def o6q3x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad305
private def o6q3x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad305
private def o6q3x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad305
private def o6q3x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad305
private def o6q3x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad305
private def o6q3x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad305
private def o6q3x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad305
private def o6q3x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad305
private def o6q3x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad305
private def o6q3x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad305
private def o6q3x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad305
private def o6q3x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad305
private def o6q3x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad305
private def o6q3x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad305
private def o6q3x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d11
private def o6q3x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d11
private def o6q3x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d11
private def o6q3x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d11
private def o6q3x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a688
private def o6q3x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f29c
def plan6q3 : List Round := [(10,o6q3x0),(61,o6q3x1),(119,o6q3x2),(348,o6q3x3),(543,o6q3x4),(1166,o6q3x5),(2947,o6q3x6),(3848,o6q3x7),(7809,o6q3x8),(11774,o6q3x9),(14245,o6q3x10),(20332,o6q3x11),(32877,o6q3x12),(50489,o6q3x13),(57691,o6q3x14),(83963,o6q3x15),(105882,o6q3x16),(118326,o6q3x17),(162292,o6q3x18),(197743,o6q3x19),(261426,o6q3x20),(368872,o6q3x21),(433585,o6q3x22),(468962,o6q3x23),(546165,o6q3x24),(588159,o6q3x25),(679364,o6q3x26),(1083936,o6q3x27),(1227083,o6q3x28),(1467814,o6q3x29),(1555421,o6q3x30),(2053685,o6q3x31),(2166190,o6q3x32),(2531555,o6q3x33),(2941299,o6q3x34),(3240818,o6q3x35),(3732271,o6q3x36),(4277607,o6q3x37),(4472013,o6q3x38),(5545264,o6q3x39),(5781200,o6q3x40),(6275577,o6q3x41),(6534330,o6q3x42),(8258831,o6q3x43),(10304056,o6q3x44),(11063491,o6q3x45),(11458577,o6q3x46),(12280398,o6q3x47),(13595036,o6q3x48),(14055844,o6q3x49),(16538025,o6q3x50),(18176960,o6q3x51),(19934794,o6q3x52),(21817143,o6q3x53),(22473252,o6q3x54),(24530581,o6q3x55),(25978498,o6q3x56),(26726033,o6q3x57),(30708545,o6q3x58),(37011975,o6q3x59),(38978966,o6q3x60),(39991354,o6q3x61),(42075163,o6q3x62),(50015053,o6q3x63),(53741324,o6q3x64),(60409697,o6q3x65),(61814515,o6q3x66),(64697512,o6q3x67),(69209634,o6q3x68),(75588028,o6q3x69),(80653661,o6q3x70),(85969737,o6q3x71),(89656928,o6q3x72),(95408521,o6q3x73),(103502487,o6q3x74),(107737340,o6q3x75),(116595554,o6q3x76),(128423603,o6q3x77),(130893217,o6q3x78),(143779788,o6q3x79),(146467188,o6q3x80),(154755766,o6q3x81),(160473625,o6q3x82),(169345680,o6q3x83),(181741270,o6q3x84),(188188231,o6q3x85),(191475284,o6q3x86),(198178383,o6q3x87),(219346552,o6q3x88),(234371394,o6q3x89),(242166869,o6q3x90),(258339575,o6q3x91),(266723142,o6q3x92),(279679019,o6q3x93),(307000902,o6q3x94),(311742141,o6q3x95),(356925699,o6q3x96),(373025107,o6q3x97),(401060175,o6q3x98),(418622279,o6q3x99),(436754938,o6q3x100),(442928057,o6q3x101),(461840496,o6q3x102),(494699149,o6q3x103),(515237580,o6q3x104),(536408990,o6q3x105),(543609010,o6q3x106),(565644440,o6q3x107),(588343089,o6q3x108),(603850478,o6q3x109),(611718133,o6q3x110),(660550758,o6q3x111),(703429984,o6q3x112),(712250315,o6q3x113),(730139562,o6q3x114),(757602647,o6q3x115),(785833279,o6q3x116),(795416501,o6q3x117),(854769496,o6q3x118),(875272801,o6q3x119),(906716613,o6q3x120),(949950439,o6q3x121),(1006145595,o6q3x122),(1052867449,o6q3x123),(1113536148,o6q3x124),(1163928766,o6q3x125),(1202831123,o6q3x126),(1242700611,o6q3x127),(1269825410,o6q3x128),(1325404700,o6q3x129),(1368271485,o6q3x130),(1397421386,o6q3x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q3x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q3x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q3x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q3x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q3x4 : List Note := unpackNotes 44 583 72 72 584 582 0x2d019fa91a01001178080080080084f818a105030040040040047336aee2002f01800140c00000000390a4005e0000c000a0600000022591902008480c4820092d282d5
private def o71q3x5 : List Note := unpackNotes 44 583 73 73 584 582 0x2901afd9588040040045e0200200200200200215e1620180239ab49ab40002f00000180140600000e4473880005e001406000000c0000a8a924525400900c4804bf90cf9
private def o71q3x6 : List Note := unpackNotes 44 584 74 75 584 582 0x2901707c690abc2c4018022f010010010010010010010010011cd59535a40002f0000000000060721065680005e0000000a018000015250da4a00480304802b5843d9d
private def o71q3x7 : List Note := unpackNotes 44 584 75 76 584 579 0xa4bca121008008018010010af0b1005006008008008008008008559bdb91000050060000000000000c0027e5a4000000000000000a00c01281d8a925002400c1200acca8a9d1
private def o71q3x8 : List Note := unpackNotes 44 585 76 77 584 582 0x520295b965088040040045e0215e162003004004004004004004735648b4a50000180bc00001400c0000000721b39c880001400c0bc00300000000001903dc5a40900181202c9400a00625445649a2a305
private def o71q3x9 : List Note := unpackNotes 44 585 76 77 584 582 0xa405c3fc4a35008008008bc040040040040042bc2c4006008008e6ad29f2d20001780000180000000e447b4a50000bc00001400c0000600000422231b38d0896009001812024a7e2256b4d
private def o71q3x10 : List Note := unpackNotes 44 585 77 78 584 582 0x16d7a23712114ac40050018022f010010010010010010010010010011cd59c26e29001780000000000c0005001800e449fa5a4005e0000002800c0000000060111d10bc9421d002400302401db294c8375
private def o71q3x11 : List Note := unpackNotes 44 585 77 79 584 579 0x130d7871148040042bc2c4002800c010010010010010010010010ab221f1250001400600000000000030000037fdc5200000000000000140060001800e88f34b2874009000604803b01d55c3a9
private def o71q3x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a0018000000000000003001d1b6e71487400900060480014003076f4aa88bdd
private def o71q3x13 : List Note := unpackNotes 44 586 78 80 584 582 0xb404f29fcb1074020022faf0003162000a00180200200200200200200200239ab27739e24005e00002800600000000000019c8611d8750000602f00001400300000000003a10b744945928002800612801200060249158d2189a609
private def o71q3x14 : List Note := unpackNotes 44 586 79 80 584 582 0x5a028a9f156411008008bc040040042bc000c588002800300400400400400473567936f2d400000cbc0000500060000000000e44ebe9e24005e000018000000000190c019875024000c049602500050006129a2b82aace263d
private def o71q3x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000002111138ba789044b000140018120003012024a61ba32fe685
private def o71q3x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e00000000280030000000060111d1e1fbcb107400900018090076cb23cdf6ad
private def o71q3x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006003a44eb455d07400028001812000301200eedc66c0b6e1
private def o71q3x18 : List Note := unpackNotes 44 586 80 82 584 579 0x26185e188852010010af0b100014000c010010010010010010010010ab2389e38f4000000014000c0000000006000007f1f7f4900002800180000000000000006003a323db27683a0048000602400014000c1d8d347d61715
private def o71q3x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c000000000001800e8fda67f450740090000c04803b5ecad69b749
private def o71q3x20 : List Note := unpackNotes 44 586 81 82 584 582 0x1480a745f3a390640200215e2fb10000c010010010010010010010011cd59db36edb10000bc00028000c0000000001c8c2eb618a800000602f0000a000300000000003a2373d1c7a0164a00028000c2501a33bc42f66c779
private def o71q3x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c000030000000003218546618a8058480003012000050000c69aca5a999fa7c9
private def o71q3x22 : List Note := unpackNotes 44 586 82 83 584 582 0x29014123704908620100100117808008008008008008578588000300473566ed1dbb610000bc000000018000050000c00001c89d09a747a0001780002800060000000001800015151da7676d682a00480003012012debbdcabe7ed
private def o71q3x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c2000000000000050000600001800002a4e71c9d1c81500240001804804bcc6e60c52c21
private def o71q3x24 : List Note := unpackNotes 44 587 83 84 584 582 0x148094835a9075042af0b1000030045e0200200200200200200200200239ab233974675a000000a0000c0bc0000000000000c072208fb4124a000178000000000000280003015251baef376ba09400900003009005621fd6a96ec45
private def o71q3x25 : List Note := unpackNotes 44 587 83 84 584 579 0x4b0b8d617682100800800018010010af0b100005000060080080080080080085594831a9079000000500006000000000000000c00467068ceb4000001400018000000000000129045ba092504a00480001809005663e17871cc79
private def o71q3x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e00003000000000000c849199f919d68090000140000c5928094068ad5b76c8baccad
private def o71q3x27 : List Note := unpackNotes 44 587 84 84 584 582 0xa40545b1d45b4401001001178080080080085785880000c010010011cd59983b9984880005e0000018000028000180000000e45858e585e20001780000005000030000060000001d0d290032907501a02c240000c0240696ecd0ada580cf9
private def o71q3x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce661220000000000050000300000300000000d1613f9617880d0024000060120000140000c2d8663eeedbad2d
private def o71q3x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc00000000000140000600000600088c8cc07c661220640000280000c090000180480434edc584f30d55
private def o71q3x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000089294598ca2da20940000280000c0900001804802b90ab99e776d7d
private def o71q3x31 : List Note := unpackNotes 45 587 85 85 584 582 0x2d014d22ba691840a8040045e0200215e00003162000050000180200200200200200239ab3a6b59d361400000c05e0000280000c00000000000e46e40b3721a800bc00003000000000000c849709bcb85ba02400dcb2d08069e339659f01901a2bd9849c72dcdb1
private def o71q3x32 : List Note := unpackNotes 45 587 85 86 584 579 0x94571ea2b9902a0100100100100100000c0080085985a80000a000030040040042bc9a44b4d232800000c000000000050000180000000074d5b3a6c280000000300000000000012371e39b90d404801acb2d08068659659f019006620105f544ade5
private def o71q3x33 : List Note := unpackNotes 45 587 86 86 584 579 0x4be2b32f8af40a8040040040040040000300200216616a0000280000600800800857945706515ce800000c00000000000000a00001800004d21d9348ca00000000c0000000140000300000000091d345c74d85012006b2cb4a0000180d0cb2cb3e03200ccdff1b2c664e19
private def o71q3x34 : List Note := unpackNotes 46 587 86 86 584 582 0xb404dcf2f373ce4048040045e02002002002002166000018b500001400003004004004735e5f15397c582002f0000003000000000014000030000e4515b994573a002f000000000c00000001400003000074249a3f32691940480f0900000c02408a895f900000c5849e60a6012694a8374b66d24e5d
private def o71q3x35 : List Note := unpackNotes 46 587 86 86 584 582 0x520279b979e6e6a0b4020020022f010010010010010010010b70b9000006e6ccdcf23373cf40002f000000000060000028000060001c8be2972f8b040002f00000000000500000c000006000a8c945656515ce81900240000300900000500000c512bea024f30530090eb35cfbb3f54e81
private def o71q3x36 : List Note := unpackNotes 46 587 87 86 584 582 0x5a028c2ef9185e9042010b700000cbee400005000006008008008008008008008008008e6ccf37231e6e72002f000000000000000600000280000372373c4c6e79e800bc000000000000a00000c000213967422f8b04093cc14c02531965967c064000014000018120000180480d1de9b9b605520eb5
private def o71q3x37 : List Note := unpackNotes 46 587 87 87 584 582 0x520250554ca0aae811008008008bc042dc2e400000c010010010010010011cd99185d3230bda0000000c0000028000035e00000000001c879b878f37390000bc00000c00000000000000500000684373b2c6e79e81200000c02409944afa8091e60a60121932cb3600000c0ca23b0a84266467eee9
private def o71q3x38 : List Note := unpackNotes 47 587 87 87 584 580 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c000003000000000001e6d8e3cdce4090000060120144afa8091e60a601322ab92804054d1ebe6c0000183b274356d2e1af1d
private def o71q3x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c0000004a12d8a8948c2f680923d7cf8b8000028000030240000180480512bea024798298049a5aecf3f74c9b4f5d
private def o71q3x40 : List Note := unpackNotes 47 587 87 87 584 582 0x290136490e6c9234148040040045e02002002002002002002002176391a08e73411fa00017800000000000c000002800003001c8a7f6f94ff090000bc000000000000500000600000180b41542c4a0ab097155c940202a47af9b00000600240000180480512bea124ad6ad47d8ca8f89
private def o71q3x41 : List Note := unpackNotes 48 587 88 87 584 582 0x14809d76bb1d76c5032010010bb17de800000c010010010010010010010011cdb9b247b1b24910000bc0000000000391a08d31a08fd0000000602f0000000000001400000c004a29fd3629fe1200a257d45c24798298048557250080a91ebe6c00000c0458ac264048427908c79756fb9
private def o71q3x42 : List Note := unpackNotes 50 587 88 87 584 582 0x5a027ab6ec7ab714068040045e0200200200217e00000c60800005000003004004004004737675dabc75db24005e000006000001400000c0000000001c8d92338d9248800bc000000030000000004a3411163411fa018ac2646d8ac26c00a257d46516cbc44d538d0c554944143c452037f80000181144954d0e4d216d8fed
private def o71q3x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a00000600000000001800039115917023649220231a3d7cf8031584c862b09b002895f508b65e21538d0c2928828496925849be36a9821
private def o71q3x44 : List Note := unpackNotes 50 588 88 88 584 582 0x29013060a73060b102163864800000c0117808008008008008008008008008e70c9b199c9b19f40002f00000000000000181c87ab67c7ab7240002f00000000002800001800002d058fcc8ebb64845b2f1054e343052510523112406ff00000301111ebe7c00c561320c561360152d934b0dd95b39855
private def o71q3x45 : List Note := unpackNotes 50 588 88 88 584 582 0x168099f8b799f8bc80a8040045e0200218e00000632400001400000c010010010010010011ce198304d98305a800000300000050000035e000000000000e44d8ca64d8cfa002f000001800000000000000500000302d2201a08f56e4862b09b0118a257d4116cbc41538d0c14944140892037f80000180888f5f3e0112da9c5bdf6d1fd889
private def o71q3x46 : List Note := unpackNotes 51 588 89 88 584 581 0x4d7312c6b98aa02a0100100100100100000300200218e19200000a00000300400400430ccfc58c67e2fa000000c0000000000140000060000000030608b18305a80000002800000c0000018000000000000efaa344d8cfa18ac26c00512bea08b65e20a9c6860a4a20a442515c7d4012b096978f700488f5f36000003005b81c89b157fc18bd
private def o71q3x47 : List Note := unpackNotes 51 588 89 88 584 579 0x273501e39a819015008008008008008000018010010cb0cd00000500000180200200218e6b987e35cc5900000060000000000000014000006000019f8a98cfc5f4000000006000000002800000c0000000064a0aa3060b50c56136000000a0000030512bea08b65e20a9c6860a4a20a02515c7d4012096978f700488f5f3e0063a78bdb3c46398f1
private def o71q3x48 : List Note := unpackNotes 51 588 89 88 584 579 0x4ff509c7fa86202a0100100100100100000300200219619a00000a00000300400400431ce6a00c73503a000000c000000000000002800000c000035cc2f1ae62c800000000c000000000000a00000300000bafe3467e2fa18ac26c00512bea08b65e20a9c6860a4a21200000302515c7d4012096978f700488f5f3e0063c672db6ca6e9925
private def o71q3x49 : List Note := unpackNotes 52 588 89 87 584 582 0x2d0183fc0641fe0d009008008bc0400400400400432c000018cd00000a000003004004004738eff506c7fa86a002f0000001800000000005000001800072734fe639a81d00178000000003000000002800000c0003111e3b91ae62c88f5f3e02762b0990c5613600512bea116cbc42a71a18525109000001957cfa5d0f3788671135803ad3a0986195d
private def o71q3x50 : List Note := unpackNotes 52 588 89 88 584 582 0xb40536959c9b4ada0620100117808008008008008008008008678000018d1000005000001b9cb41fdf720ff08800bc00000000006000000050000018000723fd40b1fea1a800bc000000000000060001cabc255473503a0de219cac25a5e3dc01223d7cf8018ac26418ac26c00512bf200000308b65e20a9c6860a4a20a1a6b3ad0f3d664b598d
private def o71q3x51 : List Note := unpackNotes 52 588 90 89 584 582 0x52025557471555d440859e1a2000000c0117808008008008008008008008008e72c9b4ab626d2b880005e00000000000000300000028000006e441fde7107f8440002f000000000000a00000180006a0b9ee987fa86a08b65e2054e3430292882958f9f4ba03788670126978f7004847af9f000000280000060c56132062b09b00a9ac933956100ccd9c1
private def o71q3x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000036a20fecf883fc220c56132062b09b0158512bea045b2f102a71a1814944140f9f4ba0378863000000c0934bc7b802423d7cf8a9ad0a48e64fe0fd9f5
private def o71q3x53 : List Note := unpackNotes 54 588 90 88 584 583 0x1680b3373f8ccdd120080085e0200200200200200219e00000634400001400000300400439cb5d98031766074002f000000006000000a000001800000007255572b1555d54000000140000032f00000000001800000082f8262513695c41dfc370608f5f3e2b018ac26418ac26c00512bea08b65e20a9c6860a4a20a0f9f4ba06f10c60000018686cfbcb6883fc2201a04a45982c64fe0f9a1d
private def o71q3x54 : List Note := unpackNotes 55 588 90 88 584 582 0x5202d3062e34c18e8148040040045e020020020020020020020021ae393337398ccdd12000178000000000006000000a000001800e4bb2fe62ecc0e80005e0000000140000030000000000060391df8a18aaaeaa14944141f3e98400000306f10ce5e94a28d0fe1b83047af9f0031584c831584d800a257d4116cbc454775ac7044da57101d0a65b940474513b8691df05a3d
private def o71q3x55 : List Note := unpackNotes 55 588 90 89 584 582 0x2d013995eb8e657c203a0100117ed800000c6e800001400000300400400400400400400400473ae69830b1a60c84005e00000000000000000ce4666e5b199ba24000000c05e000000000000005000000c00722ecbd78bb303a0512bea045b2f12f1538d0c0a4a20a07cfa5d01bc4318000006129451a0fe1b83023d7cf800c56132062b09b11299ea4628aaaea20520a65b940a8e75546df8475a65
private def o71q3x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d306420000006000000000000000ccdc363337448144afa8116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7cf80000014000003062b099031584d9ad0dfc88bb303a119049f318000006032212118815004b8ea028602996e50125702a900488681dce0734dbc5a91
private def o71q3x57 : List Note := unpackNotes 60 588 90 88 584 582 0x29017d7a9b1f5ea94034020020022f010010eb0ed0000006008008008008008e79de7e04c79f82d000000001978000000002800000600000072732bbb1ccaf940002f0000028000006000000c000000001c9a60abc6983210062b099062b09b2f00a257d4116cbc41538d0c14944141f3e9740de219c2528a343f86e0c85c903da33374482996e5012ae05520094c27c3ee322a5c94020154c6f10c600000181223102a0094474cbb9579273ddac5
private def o71q3x58 : List Note := unpackNotes 60 588 90 88 584 582 0x1680c816a39205a9a06a0100117808008008008008008008778000018f1000005000000c011cf5bebd478faf552002f00000000030000005000000c000000e4f3f0063cfc16800bc0000000000a000001800000300000391efe928e657ca2528a343f86e0cbc8f5f3e000000a000001862b099062b09b00144afa822d97882a71a1829288283e7d2e92a8f9494698321024462054012b9d4050c0a65b9404ab8154802413e1f702a5c94020153484dab337f8e261af9
private def o71q3x59 : List Note := unpackNotes 61 588 91 88 584 580 0x77d6e2c38adc58d03578800002800000300400400400400400400400400400000c00800875c8169b8902d510000000000003000000000005000000600faf4fe1f5eaa40000000000000a000000c0000018000001b986e879f82d129451a1fc370608f5f3e0062b099062b09b000000500000060a257d4116cbc41538d0c14944141f3e974268f1843995f281223102a0091d4050c0a65ba4000001812ae055200904f87dc947e4f08622c2ffbe01110bd779cc626581b2d
private def o71q3x60 : List Note := unpackNotes 64 588 91 89 584 582 0xf35b80d98b701b90357a80000140000018020020020020020020020020020000030020021deadc57715b8b22000000a000000c00000000000c000000004816938902d5100000000000000060000000014000001800ceb9843ebd5484a514683f86e0c08f5f3e0031584c818ac26c000000a000000c0a257d408b65e2054e343029288281f3e974126e0321e7e0b5096bac9a3652271b81d4050c0532dca2a86829c8796c051e013e1f3000000611f93c2121a5b9a59006865e8d1b8255f6288cd59161b61
private def o71q3x61 : List Note := unpackNotes 66 588 91 89 585 580 0x1febbc283177851206a8080000140000018010008004002001000800400200100000180080041f6b701a316e037a000000a000000c00000000000c0000000056e2b38adc5910000005000000600000000000001800000083eee44816a884a514683f86e0c08f5f3e0031584c818ac26c002895f5022d97881538d0c0a4a212000000c1f3e97411fdb3a1f5eaa42d759341489c6e0750143014cb72843414e416c051e013e1f3000000611f93c268f9f4ba0802929e38402d660bd1a370318047b8d4f8989b95
private def o71q3x62 : List Note := unpackNotes 68 588 91 89 585 579 0x20ec58b1718b163a06a848000014000001801000800400200100080040020010000018008004206bbc273177851a000000a000000c00000000000c000000005b80c98b701bd000000500000060000000000000180000000d8de456e2c884a514880000030fe1b83023d7cf800c56132062b09b000a257d408b65e2054e343029288281f3e9740fa75ea240b5442d759341489c6e0750143014cb72843414e416c051e013e1f7047e4f081f3e974002929e02016af000000617a346e10aeea90faf5522311bc4348000003031203146cd4f8989b95
private def o71q3x63 : List Note := unpackNotes 71 588 91 89 585 582 0xb61eead23b1d5a48205288800001400000180117804002001000800400200100080040023985b162c2c62c5908000002800000302f000000000000030000725de1318bbc28d0000005000000605e000000000000000180e49d9bab16e037a0a4a212000000c1f3e974bc37886704a514683f86e0c08f5f3e0031584c818ac26c002895f5022d9789cbdd884a2b716440805abc00000185e8d1b9786f10ce0b5d64d052271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d150694528b44816a8806861bc4338483486416200d042996e5010a8b9281400000180a820d0803a2dcd042dbc9
private def o71q3x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c5908000002800000300000000000000000180144b8f62ef0a34149442400000183e7d2e80de219c129451a0fe1b83023d7cf800c56132062b09b000a257d408b65e21e587f916e037a0402d5e000000c2f468dc06f10ce0b5d64d052271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d3275f10e8adc5910404ea0d0000006997a346e0378867225aeb26810092ea458ea028602996e50151725008054193e1574e5d3179bfd
private def o71q3x65 : List Note := unpackNotes 78 588 91 90 585 582 0x2d00a373f8e46e7f44074010008be56000001896800000a000000c00800400200100080040020011cc9cfc50df1f8a1ea002f0000000500000060000000000000006723ab485c7569228000000302f000000000000723162acc62c59080a257e40000018116cbc4bc2a71a180a4a20a03e7d2e806f10ce04a514681fc3706023d7cf80062b099018ac26ce4a1ca908bbc28d047e4f2800000303e7d2e97801494f00805acc0bd1a3700de219c0b5d64d029138dc075014300a65b9410d053902d80a3cd51344a28b701bd020805abc000001830ff42b63e152dc04004ea0902f468dc037886702d759340024ba901d4050c02996e509049c3c81200904521b3592f0af705c31
private def o71q3x66 : List Note := unpackNotes 82 588 91 89 585 582 0xa403223843244709a01a0080040022f00800426e139000000300200100080040023999c6e7eec8dcfea80000000065e00000280000030000000000727e28658fc50f50000bc00000500000060000006000000000e4ead1d31d5a48a000000a000000c18ac2640c561365e00a257d408b65e2054e343029288281f3e97406f10ce094a28d07f0dc19c90acaaa3162c840a65ba4000001886829c82d80a3cbc13e1f7047e4f081f3e974002929e02016b305e8d1b80de219c16bac9a0a44e37394d71f245de146814cb748000003128e04a4818744a7e5609f0fb80805acc0ff42b6054b701002750482f468dc06f10ce0b5d64d00125d488875d79f422dc06e407410690c82c401a086f10ce02092059bcf0af705c39
private def o71q3x67 : List Note := unpackNotes 84 588 91 89 585 582 0xa4032fc16725f82da0620080040022f0080040020900801200851c29200000060047343911c1b92238510000bc0000000000c000000e51b9fab2373faa00017800000a000000c00000000000c0001c8273f063f143d40de219c129451a0fe1b832f11ebe6c0000018018ac2640c5613600144afa8116cbc40a9c68605251053935c631475692281bc43180000030b5d64d052271b978ea028602996e5086829c82d80a3c027c3ee08fc9e103e7d2e8005253c0402d66721ea6308c58b210378863000000616bac9a0024ba92f1d4050c0532dca11c094901d129f804f87dc0402d6607fa15b02a5b808013a82464edaed5177851a06f10c6000000c2d75934043a41cd3b00e963fd0ad868a96e020215382a3cfc1f8bdc69
private def o71q3x68 : List Note := unpackNotes 85 588 92 89 585 581 0xa7854400000a000000600400200100080040090043402000003006a972fc15712fc171000000009000000c012000000005000000300911c138911c2880000000000000a00000060000000300000109f2511b9fd5039a3510100b5983f86e0c08f5f3600000060062b099031584d800512bea045b2f102a71a18149441418b342a1f8a1ea06f10ce0b5d64d052271b81d404fc000000c0a65b9421a0a720b6028f009f0fb823f27841a128a2054e3430100b59806014f43ab49140de218c000000c2d7593400497520750143014cb72847025240744a7e013e1f70100b5981fe856c0a96e02004ea09071f320862c59081bc431800000185aeb269104860af1401210a65b9408402d66040c9e0d1609380b9d80243fd0ad8152dc0415707d2043a4dfeb187dbb45c99
private def o71q3x69 : List Note := unpackNotes 83 588 92 89 585 582 0x800412010024010480400db6a744f097144f0ad000000028000001815800048009012000001803794bf051c4bf05c40002f00009001200000000500000030393e687bc488e144116cbc40a9c68605251052f5e54ed40fe50fe02016b307f0dbf8000001823d7cf800c56132062b09b01cae703722373faa1a128a2054e3430100b599797a3466000000606f10ce0b5d64d052271b81d4050c0532dca10d053905b0147804f87dce5d505510fc50f507fa15b02a5b808013a824bcbd1a330000003037886705aeb2680092ea40ea028602996e508e04a480e894fc027c3ee625a8460875692283fd0ab800000182a5b8082ae0fa49cbd1a3701bc43382d75934948d2d091f1d4050c0532dca02016b30064f068a901168a0209185e50862c58e804821d1e4054809410327834041201724d87dbb45c9d
private def o71q3x70 : List Note := unpackNotes 78 588 92 90 585 582 0x20900801a6d2d62e2eb162e30101500090012024006da513c20c513c2b400000005000000356000000c0000480090120037919a20ce25f82e2062b09b01782895f50116cbc4054e34301494414247d159a80240805acc0fe1b83011ebe6c000000c0e4d381f08911c2882d80a3c013e1f72f11f93c20684a2880a9c6860100b59817a34660000006037886702d759340a44e3701d4050c02996e5394cdea1a2373faa03a253f004f87dcbc100b5980ff42ae0000006054b7010013a8240bd1a3700de219c0b5d64d00092ea4075014300a65b94e4ea82a887e287a803278340808b452f1e144fe03fd0ab80000018152dc040ab83e902f468dc037886702d7593408d2d0901d4050c02996e51516a11821d5a48a00c9e1100000030121b41528024b0ff42b61a152dc0404123ca5888024106f10ce0211164c29402208441007199434661ccd
private def o71q3x71 : List Note := unpackNotes 70 588 92 90 582 582 0x4800d34b1716b8b1718080a80048000003004809001b6800dae9144f0ad07f0dc1808f5f36000000605618ac264062b09b00486e48e500482a71a18494c7c39006f205931244bf05c41489c6e03a80a180532dca5e43414e40b6028f004f87dc24b02f1880241538d0c02016b302f468cc000000c06f10ce7254e3ed4488e144004975203a80a180532dca5e65f9a640b6028f004f87dc02016af000000303fd0ad80a96e020027504817a346e01bc4339ca00c21111b9fd5046968480ea0286014cb729782016af00000030064f068101168a078513f80ff42b602a5b80815707d205e8d1b806f10ce6aaabc9443f143d4082016b3010f0107a062d25cbc6c5994cf800000180327834746010988b8899e8b01fe856c054b7011124280fa1629fd5ac03788670995120681a2e18a1d01
private def o71q3x72 : List Note := unpackNotes 63 588 92 90 581 582 0x480000030069a46ccbbc58b8c0405411ebe7c012000000c0120240cb2d08036d318cb32289e15a0bd1a3700de218c000000d58b5d64d029138dc075014300a65b94242b8154802404f87dc2485bd76803790e0332a25f82e20bd1a3700de219cbc5aeb268004975203a80a180532dca123879024012027c3ee0100b5980ff42ae0000006054b701392927aa224470a20bd1a3700de219cbc5aeb26811a5a1203a80a180532dca0100b578000001803278340808b4503c289fc07fa15b0152dc04e536162088dcfea829fd5ac03788672f16bac9a0100b57800000181e020f40b4972f02cca68c00c9e0d030084c40899e8b01fe856c054b701118b841a821f8a1ea0220826ea37000000302d1247adc01a080c9e0d016883855200d042a5b80808074cf1a2e18a1d01
private def o71q3x73 : List Note := unpackNotes 54 588 92 25 581 581 0x659680036a22d62e0b1718080a83a80a100a65b900ae0550012027c3ec10b7aec00d05aea58289e15a0bd1a3601bc431000000305aeb2600092ea00ea028402996e4070f204004809f0fb1a67422200342b1559897e0b882f468d806f10cc0b5d64c046968401d405080532dc8497371a40091065f06078513f01fe85580000018152dc004cb2788488e14414fead4037886605aeb26047aea900ea02841065f0605994cf00000030064f06030084c01133d1407fa15a02a5b801168af9808dcfea808813751b0000003543c041e02037f538f166534400c9e0c34601098020050b5070ff42b4054b7003a6576dab2a6991d35
private def o71q3x74 : List Note := unpackNotes 51 588 92 26 584 582 0xdd7b29da1dc9e34940940532dc82410c82c0034d08b58b82c5c60202a037886602d7593048395acd00480a65b9048670108006da0b5d4b0513c2b407fa15a0152dc10000001ab121407c04cb5b28037886602d75930480c15e200480a65b9048afc7d6006f2158aacc4bf05c407fa15a0152dc017890a03e014fead401bc433016bac98242a6e58002420cbe0c05994d100193c20000000c0c021305a28b2c38488e14407fa15a0152dc00121407c0202ccf9c040de219938832f83004dd46c000000c078083c0037f5380b329a2003278300c021302226ea86046e7f5404410d0923d64000000c0341026ea3a020f0107804241b22c9004820193c1804242af638b2a6991d39
private def o71q3x75 : List Note := unpackNotes 44 588 92 26 581 582 0xd4cc99d6e4f1a4a04a037886612086416001a689a487c162e30101503fd0ad00a96e0024046593802406f10cc243380840036d137aae0289e15a05994d100193c20000000c0c02130561133d1403fd0ad00a96e00241e52c4002406f10cc2457e3eb003790306b2025f82e205994d100193c1806010982f00142d401fe8568054b70012215b158012037886604197c18026ea36000000603c041e2d1c1375824470a21c2cca68800c9e0c030084c00a409978a0048201816945c29672d8000001990447ff4021487af04c4c77088026ea3a01e020f06f4853c8cc460961d69
private def o71q3x76 : List Note := unpackNotes 39 588 92 26 581 582 0x6a664ceb7278d2502502a5b80090491eb600d344d243e0b1718080a803278300c02130122127fcc012054b70012083855001b689bd570144f0ad009ba8e807808400000006ac46261f01d9bf6e003278300c02130120fcbd0c012054b700121a6a08801ba818359012fc171009ba8e8078083c5623130f80a76f0700193c18060109800265e2801200c0b4a029672e80447ff800000060683fc411071167424470a20409ba8e8083c041e018821a840000000602a0a40776150048214b397404111ffd00a4456bdec460961d6d
private def o71q3x77 : List Note := unpackNotes 34 588 92 26 581 582 0x1a90901c5c9e34940940193c18241247ad8034d1b032342c5c60202a026ea3a01e020f048609379004803278304820e154006da463fd38513c2b40a59cba0111ffe000000181a0ff10ac57878c8026ea3a01e020f0481b22c9004803278304869a822006ca2557db84bf05c40a59cba0111ffd00d07f88361a679a4013751d00f010785416d2020024100c9e0c0201816943c0e8ca180000019109cf7400290fb6900488e1440241a829a788000000605208079b40c460961d6d
private def o71q3x78 : List Note := unpackNotes 30 588 92 26 580 581 0x2290901c5c9e34940940193c18020e154006d44954350b1718080a809ba8e8078083c00d916480240193c18069a82200684563e80a27856814b39740223ffc00000030341fe200d33cd2009ba8e8078083c016d20200240193c1868796470006b41e6e29097e0b88e14b397448223ffa021a0ff100820d79b0204dd474083c041e03a30250c80446074650c000000c09cf7400745b4944d6841add9d
private def o71q3x79 : List Note := unpackNotes 27 588 92 26 580 582 0x1a8a1f135c9e349409404dd474241070aa0034d1d78b9c2c5c60202a0a59cba0111ffd048015ea5004809ba8e84869a822006ea4f0b220513c2b458ab15b10074650c000000c09cf740460420414052ce5d0088ffe82423b414002404dd474543cb23800341910cad604bf05c4024103a328a02139ee800641a889500482088ffe80642445f9000000301504079130008418520d6841add9d
private def o71q3x80 : List Note := unpackNotes 23 588 92 26 581 582 0x1a8a1f135c9e3494094088ffe8240a69e18034d1d78b9c2c5c60202a03a328a0273dd0048634f630048111ffd04833f30a006ca4f0b220513c2b438756099003c8988000000c175cbdc3637b704401d19450139ee8001a88950048111ffd06843af58006821e381c04bf05c4024101e44c002901edd9001a0c418ec68d6841a9db9
private def o71q3x81 : List Note := unpackNotes 19 588 92 25 581 581 0xd7a48c35c9e34940940e8ca2890534f0c01ad60d998858b8c040543ab04c803c89804847ec4600903a328a2433f30a006e535e6c82144f0ad009089249e2000000608f7195c04473b7d163ab04c803c89804849a154009183a328a043af58006862a8a69ce980319dd1
private def o71q3x82 : List Note := unpackNotes 18 588 92 25 580 69 0x8bd2461ae4f1a4a04a507465142867e61400d8a753f282c5c60202a51d58264281e44c01424d0aa004941d19450a21d7ac0034a82f4b30a2785680484924f1000000307b8cae000c5a801d5826401e44c00348cf800481d19451293d2d8e980319ddd
private def o71q3x83 : List Note := unpackNotes 17 588 92 25 580 68 0xd7a48c35c9e349409540f22602407b764006ca753f282c5c60202aa2492798a3dc6571239eaa4802540f2260241773b2006aa644a18289e15a01208d1570000000c90dc6fa802424927981ee32b80c831f600901e44c00679732e980319ddd
private def o71q3x84 : List Note := unpackNotes 14 588 92 25 581 70 0x3590dbb97278d25025144924f30901edd9001b4b90f2142c5c60202ad8fd6e2a0a11a2ad028371bea009144924f30905dcec801a4c691fda4289e15203208d1568017a34e00909249e60679732e980319ddd
private def o71q3x85 : List Note := unpackNotes 11 588 92 25 580 69 0x1ac86ddcb93c6928129423455a1232597480372e43c850b1718080a8124cc70379bc10f34fa9ac012508d156848a9ed3600d2ed81ca10513c2a409521e723ee980319de1
private def o71q3x86 : List Note := unpackNotes 10 588 92 25 580 69 0x8b21b772e4f1a4a04a508d156828a9ed3600d4b7179782c5c60202a049331c0de6f040cc42e1d0049423455a01c21fa00352e1ede4fdcf3c1e05
private def o71q3x87 : List Note := unpackNotes 9 588 92 25 580 69 0x8b21b772e4f1a4a04a508d1568287087e800d2a5704582c5c60202a049331c0de6f04036f38d004823455a128cf748fdcf3c1e11
private def o71q3x88 : List Note := unpackNotes 9 588 92 25 579 68 0x1aada4cbb93c692812a824998e487087e800d96e48ea858b8c04054352e1180e69580002c2d6009024998e08cf748fdcf3c1e11
private def o71q3x89 : List Note := unpackNotes 8 588 92 25 580 68 0x6ab6932ee4f1a4a04aa1cd2b01209d71980355b923aa162e30101503cd3f624275c6600d0734ac00410520fdcf3c1e11
private def o71q3x90 : List Note := unpackNotes 7 588 92 25 580 68 0x35033a3b7278d250255079a7ec504eb8cc01b33f2c90a162e3010190275c6600d03cd3f60410520fdcf3c1e11
private def o71q3x91 : List Note := unpackNotes 5 64 92 25 580 68 0x12819d1db93c69289283cd3f602517a35880c60235d058b8c0431a0eecf0fdcf3c10e90
private def o71q3x92 : List Note := unpackNotes 4 588 93 25 580 68 0x25033a3b393c692812aa8c571c1060827006a71ef4c913fd6c1e39
private def o71q3x93 : List Note := unpackNotes 4 588 93 25 579 68 0xd2dfd61ce4f1a4a04a3eb9b6820c104e00d31ef4c913fd6c1e39
private def o71q3x94 : List Note := unpackNotes 4 588 93 25 579 67 0x52dfd61ce4f1a4a04a3eb9b68121aa8a00d2348f0513fd6c1e39
private def o71q3x95 : List Note := unpackNotes 4 588 93 25 579 68 0xd066dcb0e4f1a4a04a0a4e898121aa8a00d2348f0513fd6c1e39
private def o71q3x96 : List Note := unpackNotes 4 588 93 24 579 67 0x50cdb961c9e3494094293a2606b0a250069e8f8c513fd6c1e39
private def o71q3x97 : List Note := unpackNotes 4 588 93 23 579 67 0x519b72c393c6928128a4e8981c876b0034a0c6cd13fd6c1e39
private def o71q3x98 : List Note := unpackNotes 4 588 93 23 579 68 0xd6d825a393c6928128aa441c1c876b0034a0c6cd13fd6c1e39
private def o71q3x99 : List Note := unpackNotes 3 64 93 23 580 68 0x96d825a393c692892473ee7020a0c6cd13fd6c10e9c
private def o71q3x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b071c
private def o71q3x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b071c
private def o71q3x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9736
private def o71q3x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
private def o71q3x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9736
def plan71q3 : List Round := [(10,o71q3x0),(61,o71q3x1),(119,o71q3x2),(348,o71q3x3),(543,o71q3x4),(1166,o71q3x5),(2947,o71q3x6),(3848,o71q3x7),(7809,o71q3x8),(11774,o71q3x9),(14245,o71q3x10),(20332,o71q3x11),(32877,o71q3x12),(50489,o71q3x13),(57691,o71q3x14),(83963,o71q3x15),(105882,o71q3x16),(118326,o71q3x17),(162292,o71q3x18),(197743,o71q3x19),(261426,o71q3x20),(368872,o71q3x21),(433585,o71q3x22),(468962,o71q3x23),(546165,o71q3x24),(588159,o71q3x25),(679364,o71q3x26),(1083936,o71q3x27),(1227083,o71q3x28),(1467814,o71q3x29),(1555421,o71q3x30),(2053685,o71q3x31),(2166190,o71q3x32),(2531555,o71q3x33),(2941299,o71q3x34),(3240818,o71q3x35),(3732271,o71q3x36),(4277607,o71q3x37),(4472013,o71q3x38),(5545264,o71q3x39),(5781200,o71q3x40),(6275577,o71q3x41),(6534330,o71q3x42),(8258831,o71q3x43),(10304056,o71q3x44),(11063491,o71q3x45),(11458577,o71q3x46),(12280398,o71q3x47),(13595036,o71q3x48),(14055844,o71q3x49),(16538025,o71q3x50),(18176960,o71q3x51),(19934794,o71q3x52),(21817143,o71q3x53),(22473252,o71q3x54),(24530581,o71q3x55),(25978498,o71q3x56),(26726033,o71q3x57),(30708545,o71q3x58),(37011975,o71q3x59),(38978966,o71q3x60),(39991354,o71q3x61),(42075163,o71q3x62),(50015053,o71q3x63),(53741324,o71q3x64),(60409697,o71q3x65),(61814515,o71q3x66),(64697512,o71q3x67),(69209634,o71q3x68),(75588028,o71q3x69),(80653661,o71q3x70),(85969737,o71q3x71),(89656928,o71q3x72),(95408521,o71q3x73),(103502487,o71q3x74),(107737340,o71q3x75),(116595554,o71q3x76),(128423603,o71q3x77),(130893217,o71q3x78),(143779788,o71q3x79),(146467188,o71q3x80),(154755766,o71q3x81),(160473625,o71q3x82),(169345680,o71q3x83),(181741270,o71q3x84),(188188231,o71q3x85),(191475284,o71q3x86),(198178383,o71q3x87),(219346552,o71q3x88),(234371394,o71q3x89),(242166869,o71q3x90),(258339575,o71q3x91),(266723142,o71q3x92),(279679019,o71q3x93),(307000902,o71q3x94),(311742141,o71q3x95),(356925699,o71q3x96),(373025107,o71q3x97),(401060175,o71q3x98),(418622279,o71q3x99),(436754938,o71q3x100),(442928057,o71q3x101),(461840496,o71q3x102),(494699149,o71q3x103),(515237580,o71q3x104),(536408990,o71q3x105),(543609010,o71q3x106),(565644440,o71q3x107),(588343089,o71q3x108),(603850478,o71q3x109),(611718133,o71q3x110),(660550758,o71q3x111),(703429984,o71q3x112),(712250315,o71q3x113),(730139562,o71q3x114),(757602647,o71q3x115),(785833279,o71q3x116),(795416501,o71q3x117),(854769496,o71q3x118),(875272801,o71q3x119),(906716613,o71q3x120),(949950439,o71q3x121),(1006145595,o71q3x122),(1052867449,o71q3x123),(1113536148,o71q3x124),(1163928766,o71q3x125),(1202831123,o71q3x126),(1242700611,o71q3x127),(1269825410,o71q3x128),(1325404700,o71q3x129),(1368271485,o71q3x130),(1397421386,o71q3x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q3 : Segment.Describes 6 13 1330644130 1417710524 0 (result 6 13 plan6q3).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q3 : Segment.Describes 71 13 1330644130 1417710524 0 (result 71 13 plan71q3).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value3 : ones 6697415 (unionWord (result 6 13 plan6q3).2 (result 71 13 plan71q3).2)=6675041 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual3 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+3))+87))).card=6675041 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=3) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q3 good71q3 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value3
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q4x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q4x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q4x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a081410282090450c9141028205045e081411aee1b2000143000000001830500108ba8281
private def o6q4x3 : List Note := unpackNotes 37 582 71 71 583 582 0xa40e3dac8080115810d60c6d0a0c481090104810d011ce726a4005e000120a0c90000002a226408060601418100401004010040100401005942ea08281
private def o6q4x4 : List Note := unpackNotes 42 582 71 72 584 582 0x4004132606252a0a0c48086e31eafc49002b0180014189048090683914800bc00018481419200000054b264080603005060401004010040100401004015085d410281
private def o6q4x5 : List Note := unpackNotes 44 582 72 73 584 582 0x4734e93a98630012018900a06241b888ee248000ac00281890480900c6839124a40002f0012019200000064951902008060180080200802008020080200ac20ba820281
private def o6q4x6 : List Note := unpackNotes 44 582 72 74 579 582 0x1c883a986300120900503120dc401b8920002b000503120901200c683910a5200017800900c9000000325546408020180600200802008020080200802e14175040281
private def o6q4x7 : List Note := unpackNotes 44 582 72 75 579 581 0x540eea610000900281800635207ae248000000140c00312068340145290000030004802819200000049ba8c82010080281820100804020100804060061274175080281
private def o6q4x8 : List Note := unpackNotes 44 582 72 76 579 582 0x1c9530c600241200281890018dc41fae248000ac00050312003120241a0e46d2520000032f00120050324000000c9234640802018060020080200802008020080295d05d4100281
private def o6q4x9 : List Note := unpackNotes 44 582 72 76 579 582 0x39060d4c31800904800a0624006371190b8920002b000140c4800c48090683923e9480005e00240324000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q4x10 : List Note := unpackNotes 44 582 72 77 579 582 0x22172d4c2001209000a06240031b8886ae248015800002818904809000c68392504a4005e00012019200000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q4x11 : List Note := unpackNotes 44 582 72 77 579 581 0x543f9a984000240028180018d491f2e24800000005030003120683403814a40000600004800a064800000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q4x12 : List Note := unpackNotes 44 582 72 78 579 581 0x15117b53080000062400140c06a46deb8920000300000050301206834021f25200000024002819200000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q4x13 : List Note := unpackNotes 44 582 72 78 579 582 0x88d81a984000061209000503120dc485ab892000032b00000281890480906839309a5200001978000480050324000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q4x14 : List Note := unpackNotes 44 582 72 79 579 582 0x62220fb53080000612090002818906e2300ae248015800018904809068392761290017800000612000a064800000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q4x15 : List Note := unpackNotes 44 582 72 79 579 582 0xe45f26a618c004824000a0624000c6e24e32e248000ac0000a062412024000c68393c8d290000bc00480648000001945451902008060180080200802008020080200b27282ea0800281
private def o6q4x16 : List Note := unpackNotes 44 582 72 79 579 582 0x8936ed4c20012090002818906e27882e248015800000a062412024000c683945352900178000480648000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q4x17 : List Note := unpackNotes 44 582 72 80 579 581 0x151e04d4c200012000281800031a92276b8920000000028180003120683403264948000018000120005032400000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q4x18 : List Note := unpackNotes 44 582 72 80 579 581 0x152258d4c200000062400050301a93240b89200000c0000005030120683403f8e9480000009000281920000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q4x19 : List Note := unpackNotes 44 582 72 80 579 581 0x2a6445a9840002400050301a93f6ab892000000002818090341a00018470a94800000090002819200000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q4x20 : List Note := unpackNotes 44 582 72 81 579 582 0xe47e9da98630012090000a06241b891b9ae248000000cac000028189048090683930bb4a400000032f00120002819200000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q4x21 : List Note := unpackNotes 44 582 72 81 579 582 0x2246cad4c200120001890000a06241b89854ae248015800000281890000c4809068393b624a4005e000120192000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q4x22 : List Note := unpackNotes 44 582 72 82 579 582 0x39184d3530c60024120000a062400018dc476a0b8920002b0000050312090120000c68392742a5200017800900c9000000326ed2464080201806002008020080200802008028247417504000281
private def o6q4x23 : List Note := unpackNotes 44 582 72 82 579 581 0x151da0b53080004800028180000c6a49ce6b892000000000a06000031206834037672520000000c0012000140c90000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q4x24 : List Note := unpackNotes 44 582 72 82 579 582 0xe49cc8d4c3180090480002818900006371375e2e248000ac0000140c480003120241a0e5048094800000032f0012000140c9000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q4x25 : List Note := unpackNotes 44 582 72 82 579 581 0x153756b5308000000624000140c06a5045cb89200000018000005030120683404670a520000000c0012000140c900000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q4x26 : List Note := unpackNotes 44 582 72 82 579 582 0x8a087da98400240001890000503120dc5199eb8920056000000503120000c480906839520a2520000019780004800050324000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q4x27 : List Note := unpackNotes 44 582 72 83 579 582 0xe48cc06a618c0048240000a06240000c6e252012e248000ac00000a06240000c4809068392c2c9290000bc004806480000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q4x28 : List Note := unpackNotes 44 582 72 83 579 581 0x54a3f36a6100000006240000a06035258502e24800000000140c000031206834033069290000000300048000281920000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q4x29 : List Note := unpackNotes 44 582 72 83 579 582 0x225848b53080048240000a06240000c6e266042e2480158000000a06240000c480906839516ad2900000065e000120000a064800000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q4x30 : List Note := unpackNotes 44 582 72 83 579 582 0x2265fcb53080048240000a06240000c6e2a2ccae248015800018904809068395c2b929001780000006120000a064800000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q4x31 : List Note := unpackNotes 44 582 72 84 579 582 0x2251629a98400241200c483712e138b8920056000000140c48240000309068393720894800bc0000001848000140c90000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q4x32 : List Note := unpackNotes 44 582 72 84 579 581 0x1952e11cd4c20001200c06a4dc792e24800000030120683403a6ae94800000180001200005032400000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q4x33 : List Note := unpackNotes 44 582 72 84 579 581 0x195371c8d4c2000000c024000050301a93a68ab892000000c00000005030120683404d21c9480000009000028192000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q4x34 : List Note := unpackNotes 44 582 72 84 579 582 0x1889d3376a61000000612090000140c483714d1fab892000000cac000000281890480906839515ba94800000197800048000140c90000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q4x35 : List Note := unpackNotes 44 582 72 84 579 582 0x394d1dcd4c31800900001890000140c4837151596b8920002b00000140c480000c4809068395f14c9480005e00240324000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q4x36 : List Note := unpackNotes 44 582 72 85 579 582 0x2251578d4c200120900000a0624000031b897c4a2e2480158000000281890480900000c6839373c54a4005e00012019200000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q4x37 : List Note := unpackNotes 44 582 72 85 579 582 0xe4be215a986300120900000a06241b89b9d92e248000ac00000281890480900000c68393cdc54a40002f0012019200000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q4x38 : List Note := unpackNotes 44 582 72 85 579 581 0x54dce91a9840002400002818000018d49e6d9ae24800000000050300000312068340461714a400000003000480000a06480000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q4x39 : List Note := unpackNotes 44 582 72 85 579 582 0x2279b48d4c200120900000a0624000031b8a30afae24801580000002818900000c4809068395054e4a400000065e00012000028192000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q4x40 : List Note := unpackNotes 44 582 72 85 579 582 0xe518541a986300120900000a0624000031b8a829e2e248000ac000002818900000c48090683953fb84a40002f0012019200000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q4x41 : List Note := unpackNotes 44 582 72 85 579 582 0xe5414b5a986300120900000a0624000031b8a9fd32e248000ac00000281890480900000c6839682364a40002f0012019200000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q4x42 : List Note := unpackNotes 44 582 72 85 579 582 0x22a7f2ed4c200120900000a06241b8b4111ae2480158000000281890480900000c68396c91b4a4005e00012019200000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q4x43 : List Note := unpackNotes 44 582 72 86 579 582 0x1c9a0855a986300120900000503120dc4d9210b8920002b000000503120901200000c68393aed425200017800900c9000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q4x44 : List Note := unpackNotes 44 582 72 86 579 582 0x1c9b23e9a986300120900000503120dc4ebb2ab8920002b000000503120901200000c68393d5b425200017800900c9000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q4x45 : List Note := unpackNotes 44 582 72 86 579 582 0x113aec3b53080048240000140c483713d5aaae2480158000000140c4824048000031a0e53632c94800bc000240324000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q4x46 : List Note := unpackNotes 44 582 72 86 579 581 0x153d5a3b5308000480000281800000c6a536308b8920000000000a060000031206834060c11a5200000018000120000140c9000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q4x47 : List Note := unpackNotes 44 582 72 86 579 581 0x154d8bab530800000006240000140c06a583022b89200000030000000050301206834067e2a252000000240000281920000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q4x48 : List Note := unpackNotes 44 582 72 86 579 581 0xab06009a984000240000140c06a59f884b8920000000000a060240d0680000186b986252000000240000281920000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q4x49 : List Note := unpackNotes 44 582 72 87 579 582 0x899f868d4c2001209000002818906e26b97d2e248000000656000000028189048090683939a7f529000000065e0001200000a064800000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q4x50 : List Note := unpackNotes 44 582 72 87 579 582 0x226b9763530800000061209000002818906e2734f5ae248015800018904809068393fd40d2900178000000061200000a0648000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q4x51 : List Note := unpackNotes 44 582 72 87 579 582 0xe4e69dc6a618c00482400000a062400000c6e27fa78ae248000ac000000a06241202400000c683941fde9290000bc0048064800000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q4x52 : List Note := unpackNotes 44 582 72 87 579 582 0x393fd389a9863001209000002818906e283fb3ae248000ac000000a06241202400000c68394da54d290000bc00480648000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q4x53 : List Note := unpackNotes 44 582 72 87 579 582 0x8a0feb2d4c2001209000002818906e29b4a02e24801580000000a06241202400000c683955572d290017800048064800000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q4x54 : List Note := unpackNotes 44 582 72 87 579 582 0x394da4c9a9863001209000002818906e2aaadc2e248000ac000000a06241202400000c68395d97f5290000bc004806480000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q4x55 : List Note := unpackNotes 44 582 72 87 579 582 0x8aaab54d4c2001209000002818906e2bb2f52e24801580000000a06241202400000c6839666e652900178000480648000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q4x56 : List Note := unpackNotes 44 582 72 87 579 581 0x55765dc6a6100009000002818000006352ccdc3ae248000000000140c000003120683406982fd29000000060000480000281920000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q4x57 : List Note := unpackNotes 44 582 72 87 579 582 0xe599b786a618c00482400000a062400000c6e2d3056ae248000ac000000a062400000c480906839732bbd290000000032f001200000a0648000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q4x58 : List Note := unpackNotes 45 582 90 90 584 582 0x26b658141d960506cd269dee91a39605315500090480000028000006240000018dc43995ba80000e248015800000001400000312000000c4809068390f3f00a000014800bc00024000000c90000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q4x59 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366c4f2746fcb0298aa800000000624000001400000301a90f3ef7a0000389200000000000a0000018000000c481a0d003ebd4080000520000000180001200000140000032400000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q4x60 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c4ef0e4bcb0298aa800000000624000001400000301a90faf47200003892000000030000000005000000c0481a0d00481694800005200000024000002800000648000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q4x61 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36276a687e5814c55400024000001400000301a912059c20000389200000000000a0000018090341a0000006056e2b4800005200000024000002800000648000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q4x62 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36271f9dce5814c55400024000001400000301a915b8a3a0000389200000000000a0000018090341a000000605b80ca800005200000024000002800000648000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q4x63 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3493549e6f2c0a62aa0012090000005000000c4837116e029a00003892000000032b000000002800000624120241a0e45de13280000520000000197800048000005000000c90000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q4x64 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b3626844c2e5814c55400024000001400000301a9177843a00003892000000030000000005000000c0481a0d0062c57c80000520000000180001200000140000032400000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q4x65 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a499c52379605315500000001848240000014000003120dc462c55880000e248015800000000624120241a0e475690e80000520000000197800048000005000000c90000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q4x66 : List Note := unpackNotes 45 582 90 90 579 582 0x4a581419960506cdc4c944d1cb0298aac6002412000000a0000018900000063711d5a3aa000038920002b00000005000000c48000003120241a0e47e28668000052000178009000000324000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q4x67 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdc4b6a141cb0298aac6002412000000a0000018900000063711f8a10a000038920002b00000005000000c48240480000031a0e48dcfd68000052000178009000000324000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q4x68 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366c4ade1e7cb0298aa800048000002800000600000031a92373eca0000389200000000000a0000018000000c481a0d00911c148000052000000000c0012000001400000324000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q4x69 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b371278e9e72c0a62ab180090480000028000006240000018dc4911bf080000e248000ac0000001400000312000000c48090683925f829a00001480000000032f0012000001400000324000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q4x70 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a4935dc779605315500090480000028000006240000018dc497e08280000e248015800000001400000312000000c480906839289e10a000014800bc00024000000c90000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q4x71 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdc49429a9cb0298aac6002412000000a000001890000006371289e07a000038920002b00000005000000c48240480000031a0e4b1716e8000052000178009000000324000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q4x72 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd2489920dcb0298aa80048240000014000003120dc4b1714880000e24801580000000140000031209012000000c68392f556ba000014800bc00024000000c90000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q4x73 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c47a98e1cb0298aa800048000002800000600000031a92f5562a0000389200000000000a0000018000000c481a0d00c9d0708000052000000018000120000014000003240000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q4x74 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a48dd69439605315500090480000028000006240000018dc4c9d04c80000e248015800000000624120241a0e4d2784c80000520000000197800048000005000000c90000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q4x75 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdc46239dfcb0298aac6002412000000a000001890000006371349e0a2000038920002b00000005000000c48000003120241a0e4dff8c88000052000178009000000324000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q4x76 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a48b324079605315500090480000028000006240000018dc4dff8a480000e24801580000000140000031209012000000c68393cbe3ca000014800bc00024000000c90000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q4x77 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366e22608c3e5814c55630012090000005000000c483713cbe332000038920002b00000005000000c48240480000031a0e4fce9ee8000052000178009000000324000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q4x78 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c439115dcb0298aa800048000002800000600000031a93f3a72a0000389200000000000a0000018000000c481a0d0111b5608000052000000000c001200000140000032400000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q4x79 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3710bc81872c0a62ab180090480000028000006240000018dc511b53c80000e248000ac0000001400000312000000c4809068394b5e65200001480000000032f0012000001400000324000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q4x80 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a4834a9df9605315500090480000028000006240000018dc52d797080000e248015800000001400000312000000c4809068394cd16e2000014800bc00024000000c90000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q4x81 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdc4016f44cb0298aac6002412000000a0000018900000063714cd1652000038920002b00000005000000c48240480000031a0e551860e8000052000178009000000324000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q4x82 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366c4073b6acb0298aa800048000002800000600000031a954617aa0000389200000000000a0000018000000c481a0d0157d5148000052000000000c001200000140000032400000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q4x83 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb0283669212bddf65814c554002412000000a00000189000000637155f53c2000038920056000000005000000c48000003120241a0e56b4a3280000520000000197800048000005000000c90000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q4x84 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdc42bcac4cb0298aac6002412000000a0000018900000063715ad283a000038920002b00000005000000c48000003120241a0e578b6688000052000178009000000324000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q4x85 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a487e7fc59605315500090480000028000006240000018dc578b64480000e248030744a4ac60e893800000005000000c48240480000031a0e58d8a2c80000520094db9e97929b73b00024000000c90000002ad551bd40000190201976e36105db8d7c00000302008020efb8b4041df715808020080260b6e1404c16dc180b738bc1000001750400000281
private def o6q4x86 : List Note := unpackNotes 44 582 90 90 580 581 0x12c0a0ccb028366c44cac1acb0298aa800048000002800000600000031a96362822000038920129b73d04a6dcec0000000280000060000003120683406aa8dca000014802edc6c20bb71b180024000002800000648000182db85060b6e0c4b738bb10000064100ac03fe902b00ff8c00000304022d0be640868d2a30272721e409a0584f021d3346c08050496a4834125a962782fa9100000175
private def o6q4x87 : List Note := unpackNotes 43 582 90 91 580 581 0x2581419960506cd88617fdecb0298aa8000000003120000005000000c06a4d551a74000071240176e36102edc6c600000000a00000180903460b6e146860b6e0c1b9c5d0800005200b00ffa41601ff38005a17cc89160f5d9000000c90d02c278074cd1b002092d4904125a96111ae9d4000019041cd2b040c9cc1a1d000000c908124cc7811a0584f021a6babe04a315c7408a438e98116b41af02079a7ee04cf1d75408d5516381209faed00000175
private def o6q4x88 : List Note := unpackNotes 38 582 90 91 580 582 0x124b028332c0a0d9b887e9924cb0298aac60024000000c480000014000003120dc4dce2d740000712402092d4904125a965600000005000000c48240490a92b68d0d02c279a9a8d33c800005201e69fb833c75d50355458e561a9708e01cd2b040e60d0e800000648092663c0d02c2780d35d5f0518ae3a0521c74c550d876d400001902079a7ee03269e0234000003341925a1b1e241d04eb8ce3410d35d5f019450b8ea2410582e8900000175
private def o6q4x89 : List Note := unpackNotes 33 582 90 92 581 582 0x912c0a0ccb0283669211b770996053155004125a92122092d4b1200000028000006241b88fb73ed40000712428c571d05eebb292b4513755801e69fb819e3aec8000006244feb61e240734ac1090d3c0448d0681613c947d31592000014891462b8e8da473cf15c48079a7ee3233c75d5130ca7aa380000064aa0734ac10f0d02c278887d736d40433b42ca163bacb7f0d2670102800003206202c853a000001ca0a42f46b146820582e8900000175
private def o6q4x90 : List Note := unpackNotes 30 583 90 26 581 582 0x925814192c0a0d8dc49a46304b0298a5630d35d5e0a315c704959d9c10901e69f9000000c485e8d620db557add000000e2243eb9b6829f4e380eb78d149c34d757828c5720000001839e78ac24079a7ec2469e022068526a4e0c92318b000000a448fae6da03138b2ee123869aeaf0d28c571c021c9ad1c00000312081e69fb01149a938020a4e8980415be510086864fb018b0f8c6400000ce9
private def o6q4x91 : List Note := unpackNotes 30 583 93 28 583 582 0x47bd283bb6e19d8a652803cd3f603152ee0258141b1a885be8d084b0298a54069aeaf01462b8e00e79e2b090079a7e40000006034f01103490e3f694000001c4481f5cdb45229f4e382319dd3d78034d75780a315c80000000c03935a484803cd3f61a0f98b640d01a193ec065551180000052041f5cdb402027269509040d35d5e021462b8e0102650138000000c48201e69fb01034327d8080a4e89804481aa99e04821158a9c000000ce9
private def o6q4x92 : List Note := unpackNotes 25 583 64 28 580 582 0x3534649eac39dc598941462b8e001202601e609b0948d1a485be8d0826c25388a81f5cdb4000a7d38e00048e95597c004828c57200224121aa8a0036d19641591c09244a81308009e4d6846ac00481f5cdb4009453e9c74026c66046fa00241462b8e001206b0a25001a034327d800d17cf4e80a019090d545001a083eb9b68000c8358511808d0643771a4800483220c104e0034108ac54e0669
private def o6q4x93 : List Note := unpackNotes 22 583 64 28 580 582 0x352afc082c39dc598940fae6da001202601e609b0948d1b68a3252a826c25388abe0293a260004a81308000d6846ac00481f5cdb80224121aa8a00361224ba0d1c0924304b9a0000c510c9ee002530149d13001912a04c300931726f64800903eb9b68000358512800d34210af34000648552570508820293a26000206b0a23011a0e8510229067d
private def o6q4x94 : List Note := unpackNotes 19 584 93 28 581 581 0x22957e041c33b14c9281f5cdb401366990258141b0d6885d87204b0298a2a0149d13012a04c201726f648240fae6dc0000001806b0a2506d475cec300000071090860973405884cc854120149d130912a04c30000000c315f89d48240fae6da020390ed6068406d7ec60624eafb60000003d9d
private def o6q4x95 : List Note := unpackNotes 19 584 93 28 579 70 0x3510c671b86762992514052744c1209b34c812c0a0d86da33cd9aa12c0a628abe02a9107050c12e6802884cc85412280a4e8a00000006240d6144a0d449a7dbf400000710904ba468806fd9b9c12015488380c12e690000000c0f6b37a8240293a2600390ed60682ed7d78018fff20000003d9d
private def o6q4x96 : List Note := unpackNotes 19 584 93 28 579 69 0x22886338dc33b14c9294052744c14181ffd0258141b0d68c5c3a284b0298a2a50154883850c12e68050f6b37a824a0293a2800000018a0390ed606a481413bc00000710904ba468806666f1c12015488380c12e690000000c0a4a6fc8240293a260065747c068100e9f4018fff20000003d9d
private def o6q4x97 : List Note := unpackNotes 17 584 64 28 580 69 0x4510c671ac39dc5984a50149d13000a16518e409b0948d0d689cbd63826c2538854a02a91070014304b9a0002852537e40024a0293a2801140cae8f8001a919cc59e1c04825d23440003d60b2c002402a91070024195d1f804340293a260024055ab5000440c7ff901e9d
private def o6q4x98 : List Note := unpackNotes 15 584 64 28 580 70 0x35064d0bec39dc5984a280aa441c0048594639026c252343651a7637d04d84a710aae0b29745000a12e91a2000a0f582cb000914055220a02140cae8f8001a6905572a0e02520721dac001a0594ba2800065747e010d00aa441c0090dd6a641ead
private def o6q4x99 : List Note := unpackNotes 12 584 64 28 580 4 0xc832685f61cee2cc25209748d10010017ec741361291a1a834ec6fa09b094e215a05345b2000031083fc0051542ae88004b04ba46900420f3ae2d000d2944e6b7e38150904d22c70111090b2d95c1eb1
private def o6q4x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1af54c442c39dc5984a50a68b64002402fd8e826c2523436a8933c54136129c42a033ba72000400ef000072204f930009485345b300861e75c5a001a599129de86c4a02ad31e1eb1
private def o6q4x101 : List Note := unpackNotes 10 584 93 27 580 69 0x45ea988870cec5324a50a68b640a070b7c0258141b0d4a0e9c42096053145406774e40400ef0018f9f4f6824a14d16cc000000301d952541a9814c5a800000a9d5
private def o6q4x102 : List Note := unpackNotes 10 584 93 27 579 69 0x8bd53110e19d8a6494a14d16c8142d6d5e04b028361a539fdeec12c0a628a80cee9c80801de00176905504829a2d98000000602250b08346b6ac1000000a9d5
private def o6q4x103 : List Note := unpackNotes 10 584 93 27 579 68 0xd737912fc33b14c92a819dd391216b6af0258141b0dd47bb35412c0a628a80d5240c046b5670103bf630480cee9d0000000602250b08346b6ac1000000a9d5
private def o6q4x104 : List Note := unpackNotes 10 584 93 27 579 69 0x8b9bc897e19d8a6494a06774e41439da2b04b028361a544a002012c0a628a80d5240c046b56700d20c2f0480cee9d0000000603614420344f1b1dc00000a9d5
private def o6q4x105 : List Note := unpackNotes 9 584 64 27 580 69 0x8b9bc897b0e7716612940cee9c8005198329209b0948d0d29cc9b1d04d84a710a80d5240c0008d6ace0000850924002406774e8024a34378c54e1
private def o6q4x106 : List Note := unpackNotes 9 584 64 27 579 68 0x1ad9d1b72c39dc5984aa06a9206009198329209b0948d0d954f17ea09b094e2150c1139e800048ceb000023e096000480d5240404234378c54e1
private def o6q4x107 : List Note := unpackNotes 9 584 64 27 579 68 0x1ad9d1b72c39dc5984aa048ceb000913e823609b0948d0d554f17ea09b094e2150943b7080015304100004b84ef800480919d68041da873054e1
private def o6q4x108 : List Note := unpackNotes 8 584 64 27 580 68 0x35606bdfd873b8b309544a1db8401227d046c1361291a1b335cdfd0826c2538864146b8620005aea2d000484a1db7c041da873054e1
private def o6q4x109 : List Note := unpackNotes 8 584 64 27 579 68 0x4ac0d7bfb0e7716612a851ae1880242e59e1826c252343557e267c826c253886407d66da00019f78c8004828d70bc041556c8054e1
private def o6q4x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5ed
private def o6q4x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452ed
private def o6q4x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad309
private def o6q4x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad309
private def o6q4x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad309
private def o6q4x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad309
private def o6q4x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad309
private def o6q4x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad309
private def o6q4x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad309
private def o6q4x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad309
private def o6q4x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad309
private def o6q4x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad309
private def o6q4x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad309
private def o6q4x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad309
private def o6q4x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad309
private def o6q4x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad309
private def o6q4x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d15
private def o6q4x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d15
private def o6q4x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d15
private def o6q4x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d15
private def o6q4x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a68a
private def o6q4x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f29e
def plan6q4 : List Round := [(10,o6q4x0),(61,o6q4x1),(119,o6q4x2),(348,o6q4x3),(543,o6q4x4),(1166,o6q4x5),(2947,o6q4x6),(3848,o6q4x7),(7809,o6q4x8),(11774,o6q4x9),(14245,o6q4x10),(20332,o6q4x11),(32877,o6q4x12),(50489,o6q4x13),(57691,o6q4x14),(83963,o6q4x15),(105882,o6q4x16),(118326,o6q4x17),(162292,o6q4x18),(197743,o6q4x19),(261426,o6q4x20),(368872,o6q4x21),(433585,o6q4x22),(468962,o6q4x23),(546165,o6q4x24),(588159,o6q4x25),(679364,o6q4x26),(1083936,o6q4x27),(1227083,o6q4x28),(1467814,o6q4x29),(1555421,o6q4x30),(2053685,o6q4x31),(2166190,o6q4x32),(2531555,o6q4x33),(2941299,o6q4x34),(3240818,o6q4x35),(3732271,o6q4x36),(4277607,o6q4x37),(4472013,o6q4x38),(5545264,o6q4x39),(5781200,o6q4x40),(6275577,o6q4x41),(6534330,o6q4x42),(8258831,o6q4x43),(10304056,o6q4x44),(11063491,o6q4x45),(11458577,o6q4x46),(12280398,o6q4x47),(13595036,o6q4x48),(14055844,o6q4x49),(16538025,o6q4x50),(18176960,o6q4x51),(19934794,o6q4x52),(21817143,o6q4x53),(22473252,o6q4x54),(24530581,o6q4x55),(25978498,o6q4x56),(26726033,o6q4x57),(30708545,o6q4x58),(37011975,o6q4x59),(38978966,o6q4x60),(39991354,o6q4x61),(42075163,o6q4x62),(50015053,o6q4x63),(53741324,o6q4x64),(60409697,o6q4x65),(61814515,o6q4x66),(64697512,o6q4x67),(69209634,o6q4x68),(75588028,o6q4x69),(80653661,o6q4x70),(85969737,o6q4x71),(89656928,o6q4x72),(95408521,o6q4x73),(103502487,o6q4x74),(107737340,o6q4x75),(116595554,o6q4x76),(128423603,o6q4x77),(130893217,o6q4x78),(143779788,o6q4x79),(146467188,o6q4x80),(154755766,o6q4x81),(160473625,o6q4x82),(169345680,o6q4x83),(181741270,o6q4x84),(188188231,o6q4x85),(191475284,o6q4x86),(198178383,o6q4x87),(219346552,o6q4x88),(234371394,o6q4x89),(242166869,o6q4x90),(258339575,o6q4x91),(266723142,o6q4x92),(279679019,o6q4x93),(307000902,o6q4x94),(311742141,o6q4x95),(356925699,o6q4x96),(373025107,o6q4x97),(401060175,o6q4x98),(418622279,o6q4x99),(436754938,o6q4x100),(442928057,o6q4x101),(461840496,o6q4x102),(494699149,o6q4x103),(515237580,o6q4x104),(536408990,o6q4x105),(543609010,o6q4x106),(565644440,o6q4x107),(588343089,o6q4x108),(603850478,o6q4x109),(611718133,o6q4x110),(660550758,o6q4x111),(703429984,o6q4x112),(712250315,o6q4x113),(730139562,o6q4x114),(757602647,o6q4x115),(785833279,o6q4x116),(795416501,o6q4x117),(854769496,o6q4x118),(875272801,o6q4x119),(906716613,o6q4x120),(949950439,o6q4x121),(1006145595,o6q4x122),(1052867449,o6q4x123),(1113536148,o6q4x124),(1163928766,o6q4x125),(1202831123,o6q4x126),(1242700611,o6q4x127),(1269825410,o6q4x128),(1325404700,o6q4x129),(1368271485,o6q4x130),(1397421386,o6q4x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q4x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q4x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q4x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q4x3 : List Note := unpackNotes 41 582 71 71 583 582 0xb40e3dac8080117810de0c710a0c0200400801002004008e759352002f0000005060000002a226408060601418100401004010040100401005942ea08281
private def o71q4x4 : List Note := unpackNotes 44 582 72 72 584 582 0xb4067ea4d008008bc0400400400428c0c528281802002002002399f5771001780c000a06000000001c852002f00006000503000000152c8c830903120281812525042694175
private def o71q4x5 : List Note := unpackNotes 44 583 73 73 584 582 0xa406bf6562010010011780800800800800800857858806008e6ad26ad0000bc00000600501800003911ce2000178005018000003000042224914912c012030900a031253f90cfd
private def o71q4x6 : List Note := unpackNotes 44 584 74 75 584 582 0x2901707c690abc2c4018022f010010010010010010010010011cd59535a40002f0000000000060721065680005e0000000a018000015210da420048030480335843da1
private def o71q4x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb48000000000000001401802103f15a4200280302400c1200ccca8a9d5
private def o71q4x8 : List Note := unpackNotes 44 585 76 77 584 582 0x520295b965088040040045e0215e162003004004004004004004735648b4a50000180bc00001400c0000000721b39c880001400c0bc00300000000001d0907d8b48240592801400c4a0345649a2a305
private def o71q4x9 : List Note := unpackNotes 44 585 76 77 584 582 0xa405c3fc4a35008008008bc040040040040042bc2c4006008008e6ad29f2d20001780000180000000e447b4a50000bc00001400c00006000003a1a31b38d0680b09001812034b7e2256b51
private def o71q4x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c02232219929432000a003024003024021b294c8379
private def o71q4x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff714800000000000000500180006003223dd2d2190002800c09000604804301d55c3ad
private def o71q4x12 : List Note := unpackNotes 44 585 78 79 584 579 0x14eff3c28a40200215e16200140030040040040040040040040042acc2fb0ea00000005000c0000000030000043ed125000140030000000000000006003236dce290c8012000c090086f4ca883e1
private def o71q4x13 : List Note := unpackNotes 44 586 78 80 584 582 0x2d013ca7f2c41d008008bebc000c5880028006008008008008008008008008e6ac9dce789001780000a0018000000000000672184761d4000180bc00005000c00000000008928859a24212801200060240158d2189a609
private def o71q4x14 : List Note := unpackNotes 44 586 79 80 584 582 0xb405153e2ac82201001178080080085780018b100050006008008008008008e6acf26de5a8000019780000a000c0000000001c89d7d3c4800bc0000300000000003212300e61d4090164a000a000c2501a2b82aace263d
private def o71q4x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001d0d138ba78903405848001812034b61ba32fe689
private def o71q4x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006011191e1fbcb106400900018090086cb23cdf6b1
private def o71q4x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006003244eb455d0640090001812010edc66c0b6e5
private def o71q4x18 : List Note := unpackNotes 44 586 80 82 584 579 0x26185e188852010010af0b100014000c010010010010010010010010ab2389e38f4000000014000c0000000006000007f1f7f49000028001800000000000000060032323db276832004800060240218d357d60719
private def o71q4x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c000000000001800c8fda67f450640090000c0480435ecad69b74d
private def o71q4x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e00014000600000000008446e7a38f45928000a00030940090000c04922bbc44f66c775
private def o71q4x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c000030000000003218546618a8120000c04960250000a000184a68aca5a999fa7a9
private def o71q4x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c0000000003000042223b4fcedb1044b000050000c09000060240494debbdcabe7f1
private def o71q4x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c200000000000005000060000180000224e72c9d1e811000028000302400018048053cc6e60c52c25
private def o71q4x24 : List Note := unpackNotes 44 587 83 84 584 582 0x29012906b520ea0855e16200006008bc0400400400400400400400400473564672e8ceb4000001400018178000000000000180e4411f6824940002f000000000000050000602a42375e66ed841080000a0000c0900003009006621fd6a96ec49
private def o71q4x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad0000005000060000000000000424116e8249410801200006012000028000306663e17871cc7d
private def o71q4x26 : List Note := unpackNotes 44 587 84 84 584 582 0x2d01330833308d02a010011780800857800018b100005000030040040040040040047356585ae585e200000c05e00000000a00006000000039148279483c800000280001af00001800000000000644667e4675a0164a0000a00006094068cd5b76c8baccb1
private def o71q4x27 : List Note := unpackNotes 44 587 84 84 584 582 0x2901516c7516d10040040045e0200200200215e162000030040040047356660ee6612200017800000600000a00006000000039161639617880005e000000140000c0000180000007424a401ca41e40480000a000062c240000c0240698ecd0ada580cfd
private def o71q4x28 : List Note := unpackNotes 44 587 84 85 584 579 0x4b85a6b85ba0080080080080080080080080080000c0080085780a2d6ea2da200000000006000000000a0000600000cc19ccc24400000000000a000060000060000000122c27f2c2f101200480000c02403186640eedb8d31
private def o71q4x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc00000000000140000600000600088a8cc07c6612205400900000c04804b4edc584f30d59
private def o71q4x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000089094598ca2da208400900000c04803390ab99e776d81
private def o71q4x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e00001800000000000645c26f2e16e800dcb2d08069e339659f01901a33d9849c72dcdb5
private def o71q4x32 : List Note := unpackNotes 45 587 85 86 584 579 0x4a2b8f515cc815008008008008008000060040042cc2d4000050000180200200215e4d225a691940000060000000000280000c000000003a6ad9d3614000000018000000000000dc78e6e435001acb2d08068659659f019007620105f544ade9
private def o71q4x33 : List Note := unpackNotes 45 587 86 86 584 579 0x25f15997c57a05402002002002002000018010010b30b5000014000030040040042bca2b8328ae7400000600000000000000500000c00002690ec9a46500000000600000000a0000180000000074d171d3614006b2cb4a0000180d0cb2cb3e03200ecdff1b2c664e1d
private def o71q4x34 : List Note := unpackNotes 46 587 86 86 584 582 0x5a026e7979b9e72024020022f010010010010010b300000c5a80000a0000180200200239af2f8a9cbe2c10017800000180000000000a0000180007228adcca2b9d0017800000000600000000a0000180003a268fcc9a46500f0900000c02408a895f50b093cc13c00003012696a8374b66d24e61
private def o71q4x35 : List Note := unpackNotes 46 587 86 86 584 582 0x29013cdcbcf373505a01001001178080080080080080080085b85c80000373666e7919b9e7a00017800000000030000014000030000e45f14b97c582000178000000000028000060000030005454a2b2b28ae740a80120000180480a257e400003024f305300910b35cfbb3f54e85
private def o71q4x36 : List Note := unpackNotes 46 587 87 86 584 582 0x1680a30bbe4617a4108042dc000032fb90000140000180200200200200200200200200239b33cdc8c79b9c800bc000000000000001800000a00000dc8dcf131b9e7a002f000000000000280000300009424d834d17c58202531965967c06400900000301202895f5091d4761e605520eb5
private def o71q4x37 : List Note := unpackNotes 46 587 87 87 584 582 0x1480941553282aba044020020022f010b70b9000003004004004004004004736646174c8c2f680000003000000a00000d780000000000721e6e1e3cdce40002f000003000000000000001400001a1091b9d9e373cf40480512bea26123cc14c0243265966c000018190223b0a84266467eee9
private def o71q4x38 : List Note := unpackNotes 47 587 87 87 584 580 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c00000300000000000123cdb2c79b9c80900a257d4048f3053009d155c940202ae8f5f3e00000140000183b274356d2e1af1d
private def o71q4x39 : List Note := unpackNotes 47 587 87 87 584 582 0x5a026823ccd047e8020022f010010010010010010bb0000062f400002800003004004736e53fbbca7f84800bc0000000300000000000a00000c0072282a6e505584005e000000001400001800000600000021362a25230bda23d7cf805c2400000c0480512bea02479829804a262ecf3f74c9b4f61
private def o71q4x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c00000300a8ab39ab1282ac20548f5f3e00000140000181200000c02402895f50123cc14c02443136e97d8ca8f85
private def o71q4x41 : List Note := unpackNotes 48 587 88 87 584 582 0x29013aed763aed8a064020021762fbd00000180200200200200200200200239b73648f63649220001780000000000723411a63411fa0000000c05e00000000000028000018009453fa6c53fc242895f50123cc14c0257155c940202a47af9f000000a000006558ac2643d8ac26c44873d156c79756fb9
private def o71q4x42 : List Note := unpackNotes 50 587 88 87 584 582 0x16809eadbb1eadc501a01001178080080080085f80000318200001400000c010010010011cdd9d76af1d76c9001780000180000050000030000000000723648ce364922002f00000000c00000000128d04458d047e8c5613218ac26c6c0512bea3a8b65e22ea9c68632a4a20a2622901bfc00000c0891ebe7c44978a8b4d216d8fed
private def o71q4x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a000006000000000018000350d59170236492201a47af9f23031584c862b09b002895f508b65e21538d0c2928828698925849be36a9825
private def o71q4x44 : List Note := unpackNotes 50 588 88 87 584 582 0x1480b060a73060b102163864800000c0117808008008008008008008008008e70d3633393633e80005e0000000000000030391ead9f1eadc90000bc0000000001400000c000018a869448ebb648a9c68614944148c452037f80000180891ebe7c018ac26431584d80144afa8896eab519d95b39855
private def o71q4x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e0000060000000000000028000018168f56ad8f56e4802895f52345b2f10a9c686149441408a406ff00000301123d7cf8031584c8896c71525f6d1fd889
private def o71q4x46 : List Note := unpackNotes 51 588 89 87 584 581 0x2d7312c6b98aa02a0100100100100100000600400431c32400002800000c010010010c367e2c633f17d000000c00000000002800000c00000000c1822c60c16a0000001400000600000180000000000013630789b19f40144afa845b2f10a9c6861494414a84c571f5004bc274bc7b80248f5f3e000001400000631584c82dbc676b157fc18bd
private def o71q4x47 : List Note := unpackNotes 51 588 89 87 584 579 0xb9a80f1cd40c80a804004004004004000018010010cb0cd00000a00000300400400431dae61f8d731640000030000000000000014000006000033f15319f8be80000000180000000140000060000000060c08e3060b500512bf2000003116cbc42a71a1852510501315c7d401209d2f1ee00923d7cf8031584c831e22aab3c46398f1
private def o71q4x48 : List Note := unpackNotes 51 588 89 88 584 579 0x4ff509c7fa86202a0100100100100100000300200219619a00000a00000300400400431ce6a00c73503a000000c000000000000002800000c000035cc2f1ae62c800000000c000000000000a00000300000cfc43c67e2fa00512bea08b65e20a9c6860a4a20a02515c7e4000006012096978f700488f5f3e0062b0990630111ab6ca6e9925
private def o71q4x49 : List Note := unpackNotes 52 588 89 88 584 582 0xb40507f80c83fc1a0120100117808008008008008658000018cd00000500000180200200239c73fd41b1fea1a800bc000000300000000000500000180007239a7f31cd40e800bc000000000c00000000500000180006235cbe71ae62c8031584c9398ac26c00512bea08b65e20a9c6860a4a20a327cfa61000001931bc4338096978f7004a263532cc3a09861959
private def o71q4x50 : List Note := unpackNotes 52 588 89 87 584 582 0x2d019b4ace4da56d031008008bc0400400400400400400400433c000018d100000a000003739707f7dc83fc22002f00000000003000000050000018000727fa8163fd435001780000000000000c000397780ed1cd40e813a5e3dc0135a3d7cf8031584c862b09b002895f508b65ea0000031538d0c29288287cfa5d0d3540dc3bd664b598d
private def o71q4x51 : List Note := unpackNotes 52 588 90 88 584 582 0x29015557471555d440859e1a2000000c0117808008008008008008008008008e72d36956c4da5710000bc00000000000000c00000140000037241fde7107f8440002f00000000000140000030000d45cea3a1fea1a854e343052510507cfa5d2b1bc4338096978f700488f5f3e0062b09d000000c31584d800a257d454d7f0e186100ccd9c1
private def o71q4x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000036a10597c883fc220c5613600144afa9588b65e2054e343029288281f3e97406f10ce024d2f1e6000001804847af9f00a9ad0a48e64fe0fd9f5
private def o71q4x53 : List Note := unpackNotes 54 588 90 88 584 582 0x5a02ccdcfe3337448020022f010010010010010010cf0000031a200000a00000180200239cb5d98031766074005e00000000c000001400000300000001c9555cac55575500000005000000d780000000000c0000006a05f55f13695c423d7cf80acc561320c56136002895f5045b2f1054e343052510507cfa5d0378867114a5148800000604242b5b8441fe1100904b45982c64fe0f9a21
private def o71q4x54 : List Note := unpackNotes 55 588 90 89 584 582 0xa404d3062e34c18e8148040040045e020020020020020020020021ae39199b9cc666e890000bc00000000000180000014000003001c8bb2fe62ecc0e80005e00000000a00000180000000000180e4165fc11555d541f3e97406f10c600000184a5146979fc3706047af9f0018ac2640c5613600144afa8116cbc40a9c6862a332b950513695c406414cb7280908513b8691df05a41
private def o71q4x55 : List Note := unpackNotes 55 588 90 89 584 582 0x2d013995eb8e657c203a0100117ed800000c6e800001400000300400400400400400400400473ae69830b1a60c84005e00000000000000000ce4666e5b199ba24000000c05e000000000000005000000c00721a80dd8bb303a08b65e2054e3432f14944140f9f4ba037886704a514880000061fc3706047af9f0018ac2640c56136011259ea4628aaaea204a0a65b940c8e75546df8475a69
private def o71q4x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d3064200000060000000000000007bb04e333744822d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f0018ac274000003062b09b01a339881291766074064424231032000001804b8ea028602996e50125702a90048827c3ee08686d55e734dbc5a91
private def o71q4x57 : List Note := unpackNotes 60 588 90 89 584 582 0x29013ebd4d8faf54a01a010010011780800875876800000300400400400400473ce79f8131e7e0b40000000032f00000000028000006000000723995dd8e657ca00017800000a0000018000001800000000391a60abc698321062b099031584d80bc2895f5022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f2155721c4666e89024ae0552009027c3ee0545c94020155c378867012118819000000c0243a80a1888ea9fbe679273ddac5
private def o71q4x58 : List Note := unpackNotes 60 588 90 88 584 582 0x2d01902d47240b5340d4020022f010010010010010010010ef0000031e200000a00000180239eb7d7a8f1f5eaa4005e0000000006000000a0000018000001c9e7e00c79f82d001780000000001400000300000060000072d29fb11ccaf947f0dc1823d7cf9780c5613a000001862b09b00144afa822d97882a71a1829288283e7d2e81bc4339284f67ad08d306420123a80a18b8a65b9404ab8154802413e1f702a5c94020150de219c3485b8d4d7f8e261af9
private def o71q4x59 : List Note := unpackNotes 61 588 91 88 584 580 0xefadc58715b8b1a06af10000050000006008008008008008008008008008000018010010eb902d371205aa2000000000000600000000000a000000c01f5e9fc3ebd548000000000000140000018000003000000cbd3690f3f05a3f86e0c11ebe7c00c561320c56136002895f90000006116cbc41538d0c14944141f3e9740de219c04f1a66e8732be50091d4050c0a65b9404ab8156800000300904f87dcd47e4f08e22c2ffbe0110de219c10d93bd0c626581b2d
private def o71q4x60 : List Note := unpackNotes 64 588 91 89 584 582 0xf35b80d98b701b90357a80000140000018020020020020020020020020020000030020021deadc57715b8b22000000a000000c00000000000c000000004816938902d51000000000000000600000000140000018032143b43ebd5487f0dc1811ebe7c0062b099031584d800512bf2000000c116cbc40a9c686052510503e7d2e80de219c9580cecd0f3f05a7ca44e3703a80a180a65b94650d0539132d80a3c027c3ee08fc9e500000063434b734b200d1cbd1a3701bc4338257b26bccd59161b61
private def o71q4x61 : List Note := unpackNotes 66 588 91 89 585 581 0xff5de1418bbc28903540400000a000000c0080040020010008004002001000800000c0040020fb5b80d18b701bd00000050000006000000000006000000002b7159c56e2c88000002800000300000000000000c0000016b3c8a240b5443f86e0c08f5f3e0031584c818ac26c002895f5022d97881538d0c0a4a20a07cfa61000000606f10ce17d4c510faf5521489c6e0750143014cb72843414e416c051e013e1f7047e4f28000003447cfa5d0200a4a78b0805acc17a346e03788670319c0becd4f8989b95
private def o71q4x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f4000001400000180000000000000600000098060515b8b221fc36fe000000c11ebe7c0062b099031584d800512bea045b2f102a71a1814944140f9f4ba03788670b54cd48902d510a44e3703a80a180a65b9421a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468cc00000181bc433818de7fde43ebd5281890de219c21ed8a0d4f8989b95
private def o71q4x63 : List Note := unpackNotes 71 588 91 90 585 582 0xb61e75691d8ead24102944400000500000060045e01000800400200100080040020010008e61662c5858c58b210000002800000302f0000000000000180003917784c62ef0a34000000a000000c0bc000000000000000180e425a5538b701bd03e7d30800000301bc43397894a28d03f86e0c047af9f000c56132031584d8002895f50116cbc4054e34339447216a2b7164417a3466000000c06f10ce5e2d759340a44e3701d4050c02996e5043414e40b6028f004f87dc08fc9e101f3e974001494f11048a526fa240b5440240de219c0344320b1006820a65b94042a172502800000301504220803a2dcd042dbcd
private def o71q4x64 : List Note := unpackNotes 75 588 91 90 585 581 0x4fc50eb1f8a1e205200800423611d0000014000001801000800400200100080040021173ab48bc756922800000140000018000000000000001800003162bdc62c590800000140000018000000000000000006001402ddc5de14681f3e98400000180de219c094a28d03f86e0c047af9f000c56132031584d8002895f50116cbc4054e343086952245b80de82f468cc00000180de219c0b5d64d029138dc075014300a65b9410d053902d80a3c013e1f7023f278407cfa5d0005253cc8f2157515b8b2298bd1a3300000060378867222d7593408024ba9161d4050c02996e50150b9280402a0a96e02043213b9f4e5d3179bfd
private def o71q4x65 : List Note := unpackNotes 78 588 91 90 585 582 0x168051b9fc72373fa203a0080045f2b000000c4b4000005000000600400200100080040020010008e64e7e286f8fc50f500178000000280000030000000000000003391d5a42e3ab4914000000181780000000000039139e97e3162c8408b65ea000000c0a9c6865e149441407cfa5d00de219c094a28d03f86e0c047af9f000c56132031584d80e4e9af808bbc28d03e7d308000003000a4a79782016b302f468dc037886702d759340a44e3701d4050c02996e5043414e40b6028f004f87dcd50d2a448b701bd0e1fe855c0000018152dc047c027504817a346e01bc433816bac9a00125d480ea0286014cb7286824e1e4090048204f87dc045225268ef0af705c31
private def o71q4x66 : List Note := unpackNotes 82 588 91 89 585 582 0xa403223843244709a01a0080040022f00800426e139000000300200100080040023999c6e7eec8dcfea80000000065e00000280000030000000000727e28658fc50f50000bc00000500000060000006000000000e4ead1d31d5a48a0c5613a000000c18ac26c05e144afa8116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7cf9c9ed57b23162c8443414f400000185b0147804f87dcbc8fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e0750143397517fc45de1468d4702534000001870e894fc027c3ee56100b5981fe856c0a96e02004ea0905e8d1b80de219c16bac9a0024ba903a80a188866c1a1ca2dc06e406410690c82c401a086f10ce020d2059bcf0af705c3d
private def o71q4x67 : List Note := unpackNotes 84 588 91 89 585 582 0xa4032fc16725f82da0620080040022f0080041201002401000851c29200000060047343911c1b92238510000bc0000000000c000000e51b9fab2373faa00017800000a000000c00000000000c0001c8964fd63f143d42528a341fc3706047af9f2f0000014000001831584c818ac26c002895f5022d97881538d0c0a4a20a07cfa5d3908a580475692285aeb2880000030a44e3703a80a1978532dca10d053905b0147804f87dc11f93c207cfa5d000a4a780805acc17a346e72616f188c58b210b5d6510000006004975207501432f0a65b94238129203a253f009f0fb80805acc0ff42b6054b701002750482f468dc757340a5177851a16baca2000000c0874839a7601d2c7fa15b0d152dc041c1211964f004921140f564fc1f8bdc65
private def o71q4x68 : List Note := unpackNotes 85 588 92 89 585 581 0xa7854400000a00000060040020010008012008680400000600d0042972fc15712fc1710000001200000180240000000005000000300911c138911c2880000000000000a000000600000003000004a427511b9fd502016b307f0dc1811ebe7c000000a00000060c56132062b09b000a257d408b65e2054e343029288283021f94064ec6e1f8a1ea16bac9a0a44e3703a80a180a65ba4000000c43414e416c051e013e1f7047e4f0834251440a9c68602016b305e8d1b82765c343ab49142d75944000000c0092ea40ea028602996e508e04a480e894fc027c3ee02016b303fd0ad8152dc04009d4120bd1a370b4bc08862c59085aeb288000001aa090c15e28024214cb72810805acc08193c1a3c1270173b00487fa15b02a5b80892ae0fa4197a346e03b0b18e987dbb45c99
private def o71q4x69 : List Note := unpackNotes 83 588 92 90 585 582 0x11804002090080120082402006e353513c25c513c2b40240000000a00000060560024004809000000600d0724bf051c4bf05c40002f001200240000000002800000181c8b3eeff122385102a71a180a4a20a0bca9da9787f287f00805acc0fe1b83011ebe6c000000c0062b099018ac26c00144afa9ca1b801511b9fd502a71a180402d6605e8d1b978378863000000305aeb2681489c6e03a80a180532dca086829c816c051e009f0fb811f93c27231668543f143d40a96e020027504817a346e5e0de218c000000c16bac9a00125d480ea0286014cb728238129201d129f8027c3ee0100b59988557e190ead24502a5b82800000182ae0fa40bd1a372706f10ce05aeb269488d2d09230ea0286014cb7280402d660064f068c8808b45131e144fe2a4857c743162c8408743c80ad000000302504064f068083401724d87dbb45ca1
private def o71q4x70 : List Note := unpackNotes 78 588 92 89 585 582 0x82402006934bb171758b1718080a8004800901200371513c20c513c2b402400000014000000d580000060004800901200341ca5f820625f82e2002895f52f116cbc40a9c6860525105093e8acd40120805acc1fc3706047af9f00000028000001831584c9c91ca17224470a2027c3ee08fc9e12f34251440a9c68602016b305e8d1b80de218c000000c2d759341489c6e0750143014cb72843414e4e51fca9511b9fd5013e1f70100b59978ff42b6054b7050000003004ea0905e8d1b80de219c16bac9a0024ba903a80a180a65b9423812927262cd0a87e287a84045a283c289fcbc7fa15b02a5b828000001855c1f482f468dc06f10ce0b5d64d046968481d4050c0532dca02016b319386f6043ab4914048da0aa4000000c024b1fe856c3454b70101049e52c44012086f10ce02112c9852804472cca68c2422c330bd9434661ccd
private def o71q4x71 : List Note := unpackNotes 70 588 92 89 582 582 0x120037158b8b5c58b8c0405630012000001802404800dc4fd409b144f0ad00908f5f3e00000050000003062b0992b18ac26c01237247280242a71a184a98f87200d0402d667236f59d897e0b883a80a180a65b9421a0a725e5b0147804f87dc25605e31004854e3430100b5982f468dc06f10c6000000616bac9a725002888911c2883a80a180a65b9432fcd325e5b0147804f87dc0402d6607fa1570000003054b701002750482f468dc06f10ce0b5d64d39760633446e7f541d4050c0532dca02016b32f0327844000000c2022d141e144fe07fa15b02a5b8082ae0fa417a346e037886705aeb269abaa0aa21f8a1ea0478083d072d25cbc166534636064f088000001a130084c46c899e8b03fd0ad8152dc045521407d0f29fd5ac06f10ce1a5aeb2680ca5c3035a2e18a1d01
private def o71q4x72 : List Note := unpackNotes 63 588 92 89 580 582 0x24000003006928d99778b1718080a847af9f00480000060090120cb2d08037133d2d84513c2b40241bc43382d75944000000d59489c6e0750143014cb72848ae0552009027c3ee1285bd768034100b599c859d3de25f82e206f10ce0b5d64d2f0092ea40ea028602996e509387902401204f87dc0402d6607fa15b02a5b82800000180275049c90e722224470a206f10ce0b5d64d2f234b4240ea028602996e50100b5980327844000000c2022d141e144fe07fa15b02a5b8082ae0fa4e518b2ed11b9fd5037886705aeb26978402d66078084100000030b4972f05994d18032783418042620899e8b03fd0ad8152dc0424280fa23aa0ccc50fc50f500d0426ea3b01d248f59800000180682064f0680e9070aa401a08a96e02032074cf1a2e18a1d05
private def o71q4x73 : List Note := unpackNotes 54 588 92 24 582 581 0xcb2d0006c48b58b82c5c60202a1d405080a65b9015c0aa002409f0fb085bd76006a4622fde289e15a0120de21982d7594000000180125d403a80a1014cb72070f204004813e1f6359d088800d3c63f1c0f35fe04bf05c40de21982d75930234b4201d405080a65b9095cdc690024832f83078513f03fd0ad02a5b8200000030ab83e81121a7024470a206f10cc16bac9823d75480ea028420cbe0c16653440193c20000000c30084c02267a281fe8568152dc0048501f03502fbc846e7f5403413751d2a3c04200000003040dfd4e3cb329a200c9e0c34c02130040142d41c7fa15a054b700216576dab2a6991d39
private def o71q4x74 : List Note := unpackNotes 51 588 92 26 584 582 0x6ebd94ed0ee4f1a4a04a02996e412086416001a4845ac5c162e30101501bc433016bac98241cad6680240532dc82433808400371024b702289e15a012054b70004850200000001ab132d6ca00de21980b5d64c12030578801202996e4122bf1f5801a1e31f8e7216e51984bf05c4054b700048501f17853fab5006f10cc05aeb26090a9b9600090832f83016653440064f0601804268000000c0899e8a6229f2698488e144054b700048501f0080b33e70103788664e20cbe0c013751d00f01080000000c00dfd4e02cca68800c9e0c030084c000142d41a26c22b846e7f5403410d0923d64000000c0341026ea3a020f0107804241b22c9004820193c1804242af638b2a6991d3d
private def o71q4x75 : List Note := unpackNotes 44 588 92 26 581 582 0xd4cc99d6e4f1a4a04a037886612086416001b889a487c162e3010158c1fe8568054b700120232c9c01203788661219c042001b8842409e144f0ad0090064f0601804268000000c0899e8a560ff42b402a5b80090794b1000901bc4330915f8fac00d0832f8339083a08425f82e20064f0601804260000a16a2f07fa15a0152dc0048856c5600480de21981065f06009ba8e807808400000006006fea72511c0b0424470a20064f060180426005204cbc50024100c0b4a2e14b397464111ffe0000001810a43d7826263b844013751d00f01078341f390400f446ca84c460961d69
private def o71q4x76 : List Note := unpackNotes 39 588 92 26 581 582 0x1a99933adc9e34940940a96e00241247ad8034913490f82c5c60202a00c9e0c030084c048849ff30048152dc004820e154006e22218148513c2b40240f0107808c4c400000003563b37edc0064f0601804260241f97a180240a96e002434d411003420cbe0cd443f7fb097e0b880f0107808c4c3e2b14ede0e003278300c02130004cbc500240181694052ce5d0088ffe80683fc60000003057878c888d425361223851020f01078062086a0f00541480eec2600000060120852ce5d010447ff40290057a940120846ca84c460961d69
private def o71q4x77 : List Note := unpackNotes 34 588 92 26 581 582 0x1a90901c5c9e34940940193c18241247ad803711b032342c5c60202b1813751d00f01078243049bc80240193c18241070aa0037118c61e0289e15a0120447ff40341fe3000000182bc3c64ac09ba8e8078083c1206c8b2401200c9e0c121a6a08801a00c0b4a4a1225ad84bf05c40447ff4121a0ff100c34cf348b813751d00f010786416d2020024100c9e0c0201816944c0e8ca28a84e7ba200000031e157c6d4444a65fb0911c2881a829a78800000060520a4079b40c460961d71
private def o71q4x78 : List Note := unpackNotes 30 588 92 26 580 581 0x1148480e2e4f1a4a04a00c9e0c01070aa0036224aa1a858b8c0405404dd47403c041e006c8b2401200c9e0c034d411003520dfe5c8513c2b4024088ffe80683fc60000003034cf348026ea3a01e020f005b48080090064f061a1e591c001a147f2e204703b3097e0b892088ffe808683fc4020835e6c0813751d020f010780e8c09432011181d19450139ee88000000c1021020a0746bca4ad6841add9d
private def o71q4x79 : List Note := unpackNotes 27 588 92 26 580 70 0x1a8a1f135c9e34940945026ea3a12083855001b88ebc5ce162e3010158c29672e828223ffa09002bd4a0091409ba8e84869a822006d22445b58513c2b4024503a328a0a139ee88000000c28108105230a59cba0a088ffe82423b41400245026ea3a321e591c001a01ad68c01ae009097e0b88074651404e7ba0120d444a8024088ffe848488bf601500f2262000000324418520d6841adda1
private def o71q4x80 : List Note := unpackNotes 23 588 92 26 581 582 0x1a8a1f135c9e3494094088ffe8240a69e1803491d78b9c2c5c60202a03a328a0273dd0048634f630048111ffd04833f30a006c231b2fb8513c2b402403c89800bae5f000000033637b704401d19450139ee8001a88950048111ffd06843af5800682035ad180435ba95097e0b88101e44c002901edd9001a0c418ec68d6841a9dbd
private def o71q4x81 : List Note := unpackNotes 19 588 92 25 581 582 0x1af49186b93c69281281d1945090534f0c01b8b06ccc42c5c60202b18eac13200f22600908fd88c01207465142433f30a006baaf36410a2785680482249279808f71960000000604473b7d0b1d5826401e44c0121268550024307465140875eb000d06aa8a69ce980319dd5
private def o71q4x82 : List Note := unpackNotes 18 588 92 25 580 69 0x8bd2461ae4f1a4a04a507465142867e61400d8a753f282c5c60202a51d58264281e44c01424d0aa004941d19450a21d7ac0034a82f4b30a2785680484924f303dc6580000001800c5a801d5826401e44c00348cf800481d19451293d2d8e980319de1
private def o71q4x83 : List Note := unpackNotes 17 588 92 25 580 68 0xd7a48c35c9e349409540f22602407b764006ca753f282c5c60202aa2492798a3dc6571239eaa4802540f2260241773b2006aa644a18289e15a01208d1568486e37cc000000c02424927981ee32b80c831f600901e44c00679732e980319de1
private def o71q4x84 : List Note := unpackNotes 14 588 92 25 581 70 0x3590dbb97278d25025144924f30901edd9001b4b90f2142c5c60202ad8fd6e2a0a11a2ad028371bea009144924f30905dcec801a4c691fda4289e15203208d1568017a34e00909249e60679732e980319de1
private def o71q4x85 : List Note := unpackNotes 11 588 92 25 580 69 0x1ac86ddcb93c6928129423455a1232597480372e43c850b1718080a8124cc70379bc10f34fa9ac012508d156848a9ed3600d2ed81ca10513c2a409521e723ee980319de5
private def o71q4x86 : List Note := unpackNotes 10 588 92 25 580 69 0x8b21b772e4f1a4a04a508d156828a9ed3600d4b7179782c5c60202a049331c0de6f040cc42e1d0049423455a01c21fa00352e1ede4fdcf3c1e09
private def o71q4x87 : List Note := unpackNotes 9 588 92 25 580 69 0x8b21b772e4f1a4a04a508d1568287087e800d2a5704582c5c60202a049331c0de6f04036f38d004823455a128cf748fdcf3c1e15
private def o71q4x88 : List Note := unpackNotes 9 588 92 25 579 68 0x1aada4cbb93c692812a824998e487087e800d96e48ea858b8c04054352e1180e69580002c2d6009024998e08cf748fdcf3c1e15
private def o71q4x89 : List Note := unpackNotes 8 588 92 25 580 68 0x6ab6932ee4f1a4a04aa1cd2b01209d71980355b923aa162e30101503cd3f624275c6600d0734ac00410520fdcf3c1e15
private def o71q4x90 : List Note := unpackNotes 7 588 92 25 580 68 0x35033a3b7278d250255079a7ec504eb8cc01b33f2c90a162e3010190275c6600d03cd3f60410520fdcf3c1e15
private def o71q4x91 : List Note := unpackNotes 5 64 92 25 580 68 0x12819d1db93c69289283cd3f602517a35880c60235d058b8c0431a0eecf0fdcf3c10e92
private def o71q4x92 : List Note := unpackNotes 4 588 93 25 580 68 0x25033a3b393c692812aa8c571c1060827006a71ef4c913fd6c1e3d
private def o71q4x93 : List Note := unpackNotes 4 588 93 25 579 68 0xd2dfd61ce4f1a4a04a3eb9b6820c104e00d31ef4c913fd6c1e3d
private def o71q4x94 : List Note := unpackNotes 4 588 93 25 579 67 0x52dfd61ce4f1a4a04a3eb9b68121aa8a00d2348f0513fd6c1e3d
private def o71q4x95 : List Note := unpackNotes 4 588 93 25 579 68 0xd066dcb0e4f1a4a04a0a4e898121aa8a00d2348f0513fd6c1e3d
private def o71q4x96 : List Note := unpackNotes 4 588 93 24 579 67 0x50cdb961c9e3494094293a2606b0a250069e8f8c513fd6c1e3d
private def o71q4x97 : List Note := unpackNotes 4 588 93 23 579 67 0x519b72c393c6928128a4e8981c876b0034a0c6cd13fd6c1e3d
private def o71q4x98 : List Note := unpackNotes 4 588 93 23 579 68 0xd6d825a393c6928128aa441c1c876b0034a0c6cd13fd6c1e3d
private def o71q4x99 : List Note := unpackNotes 3 64 93 23 580 68 0x96d825a393c692892473ee7020a0c6cd13fd6c10e9e
private def o71q4x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b071e
private def o71q4x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b071e
private def o71q4x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9738
private def o71q4x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
private def o71q4x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9738
def plan71q4 : List Round := [(10,o71q4x0),(61,o71q4x1),(119,o71q4x2),(348,o71q4x3),(543,o71q4x4),(1166,o71q4x5),(2947,o71q4x6),(3848,o71q4x7),(7809,o71q4x8),(11774,o71q4x9),(14245,o71q4x10),(20332,o71q4x11),(32877,o71q4x12),(50489,o71q4x13),(57691,o71q4x14),(83963,o71q4x15),(105882,o71q4x16),(118326,o71q4x17),(162292,o71q4x18),(197743,o71q4x19),(261426,o71q4x20),(368872,o71q4x21),(433585,o71q4x22),(468962,o71q4x23),(546165,o71q4x24),(588159,o71q4x25),(679364,o71q4x26),(1083936,o71q4x27),(1227083,o71q4x28),(1467814,o71q4x29),(1555421,o71q4x30),(2053685,o71q4x31),(2166190,o71q4x32),(2531555,o71q4x33),(2941299,o71q4x34),(3240818,o71q4x35),(3732271,o71q4x36),(4277607,o71q4x37),(4472013,o71q4x38),(5545264,o71q4x39),(5781200,o71q4x40),(6275577,o71q4x41),(6534330,o71q4x42),(8258831,o71q4x43),(10304056,o71q4x44),(11063491,o71q4x45),(11458577,o71q4x46),(12280398,o71q4x47),(13595036,o71q4x48),(14055844,o71q4x49),(16538025,o71q4x50),(18176960,o71q4x51),(19934794,o71q4x52),(21817143,o71q4x53),(22473252,o71q4x54),(24530581,o71q4x55),(25978498,o71q4x56),(26726033,o71q4x57),(30708545,o71q4x58),(37011975,o71q4x59),(38978966,o71q4x60),(39991354,o71q4x61),(42075163,o71q4x62),(50015053,o71q4x63),(53741324,o71q4x64),(60409697,o71q4x65),(61814515,o71q4x66),(64697512,o71q4x67),(69209634,o71q4x68),(75588028,o71q4x69),(80653661,o71q4x70),(85969737,o71q4x71),(89656928,o71q4x72),(95408521,o71q4x73),(103502487,o71q4x74),(107737340,o71q4x75),(116595554,o71q4x76),(128423603,o71q4x77),(130893217,o71q4x78),(143779788,o71q4x79),(146467188,o71q4x80),(154755766,o71q4x81),(160473625,o71q4x82),(169345680,o71q4x83),(181741270,o71q4x84),(188188231,o71q4x85),(191475284,o71q4x86),(198178383,o71q4x87),(219346552,o71q4x88),(234371394,o71q4x89),(242166869,o71q4x90),(258339575,o71q4x91),(266723142,o71q4x92),(279679019,o71q4x93),(307000902,o71q4x94),(311742141,o71q4x95),(356925699,o71q4x96),(373025107,o71q4x97),(401060175,o71q4x98),(418622279,o71q4x99),(436754938,o71q4x100),(442928057,o71q4x101),(461840496,o71q4x102),(494699149,o71q4x103),(515237580,o71q4x104),(536408990,o71q4x105),(543609010,o71q4x106),(565644440,o71q4x107),(588343089,o71q4x108),(603850478,o71q4x109),(611718133,o71q4x110),(660550758,o71q4x111),(703429984,o71q4x112),(712250315,o71q4x113),(730139562,o71q4x114),(757602647,o71q4x115),(785833279,o71q4x116),(795416501,o71q4x117),(854769496,o71q4x118),(875272801,o71q4x119),(906716613,o71q4x120),(949950439,o71q4x121),(1006145595,o71q4x122),(1052867449,o71q4x123),(1113536148,o71q4x124),(1163928766,o71q4x125),(1202831123,o71q4x126),(1242700611,o71q4x127),(1269825410,o71q4x128),(1325404700,o71q4x129),(1368271485,o71q4x130),(1397421386,o71q4x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q4 : Segment.Describes 6 13 1330644130 1417710524 1 (result 6 13 plan6q4).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q4 : Segment.Describes 71 13 1330644130 1417710524 1 (result 71 13 plan71q4).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value4 : ones 6697415 (unionWord (result 6 13 plan6q4).2 (result 71 13 plan71q4).2)=6628461 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual4 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+4))+87))).card=6628461 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=4) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q4 good71q4 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value4
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q5x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q5x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q5x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a0814104f6122fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o6q5x3 : List Note := unpackNotes 37 582 71 71 583 582 0xa40e3dac8080115810d60c2768506480824086808011ce726a4005e00241205060000002a226408060601418100401004010040100401005942ea08281
private def o6q5x4 : List Note := unpackNotes 42 582 71 72 584 582 0x8c040041202129303099505066eb1eafc4d002b0180240a0c90120d003914800bc00480c480a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q5x5 : List Note := unpackNotes 44 582 72 73 584 582 0x46b4e93a98411812090061202819ba88ee268000ac090140c9012018d0039124a40002f02403120140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q5x6 : List Note := unpackNotes 44 582 72 74 579 582 0x1a883a98411812090120140cdd401b89a0002b024028192024018d003910a520001781209006000000325546408020180600200802008020080200802e14175040281
private def o6q5x7 : List Note := unpackNotes 44 582 72 75 579 581 0x440eea6100009000335a07ae268000000140c90018d06800145290000030090480140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q5x8 : List Note := unpackNotes 44 582 72 76 579 582 0x352a61046048240480140cdd41f2e268000ac0900281920018483400e46d2520000032f02412002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q5x9 : List Note := unpackNotes 44 582 72 76 579 582 0x6a0c1a98411812090120050337518eb89a0002b02400a0648006120d003923e9480005e04824018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q5x10 : List Note := unpackNotes 44 582 72 77 579 582 0xd42e5a9863001209012019ba886ae268015800900140c90120018d00392504a4005e00240031200140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q5x11 : List Note := unpackNotes 44 582 72 77 579 581 0x443f9a98400024000cd691f2e2680000003240d068003814a400006000904800503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q5x12 : List Note := unpackNotes 44 582 72 78 579 581 0x11117b5308000006240000a066b46deb89a00003000000503240d0680021f25200000482400140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q5x13 : List Note := unpackNotes 44 582 72 78 579 582 0x351b03530c600240018901200140cdd485ab89a000032b001200140c90120d0039309a5200001978009048002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q5x14 : List Note := unpackNotes 44 582 72 79 579 582 0xd441e6a618c004800189012000a066ea300ae268015800900c90120d003927612900178009000312000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q5x15 : List Note := unpackNotes 44 582 72 79 579 582 0xd45f26a6104604824048066ea4e32e268000ac09000503240480018d00393c8d290000bc090003120005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q5x16 : List Note := unpackNotes 44 582 72 79 579 582 0x3526dda9863001209012000a066ea7882e2680158009000503240480018d0039453529001780090003120005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q5x17 : List Note := unpackNotes 44 582 72 80 579 581 0x111e04d4c20001200066b489dae2680000003240d068003264948000018002412000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q5x18 : List Note := unpackNotes 44 582 72 80 579 581 0x112258d4c200000062400002819ad3240b89a00000c000000503240d068003f8e94800001209000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q5x19 : List Note := unpackNotes 44 582 72 80 579 581 0x226445a9840002400002819ad3f6ab89a000000002819206834000018470a94800001209000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q5x20 : List Note := unpackNotes 44 582 72 81 579 582 0xd47ea1a984000191812090120002819ba91b9ae268000000cac09000140c90120d003930bb4a400000032f02412000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q5x21 : List Note := unpackNotes 44 582 72 81 579 582 0xd48d95a986300120001890120002819ba9854ae268015800900c90120d00393b624a4005e0024000312000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q5x22 : List Note := unpackNotes 44 582 72 82 579 582 0x35184d353082302412024033751da82e268000ac090000a064809000063400e49d0a9480005e0480003120000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q5x23 : List Note := unpackNotes 44 582 72 82 579 581 0x111da0b5308000480019ad2739ae2680000003240d0680037672520000000c024120000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q5x24 : List Note := unpackNotes 44 582 72 82 579 582 0x35273235308230241202403375375e2e268000ac090000a064800018483400e5048094800000032f024120000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q5x25 : List Note := unpackNotes 44 582 72 82 579 581 0x113756b530800048000180000a066b5045cb89a0000001800000503240d068004670a520000000c024120000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q5x26 : List Note := unpackNotes 44 582 72 82 579 582 0xd5043ed4c31800900006240480005033754667ae268015800900c90120d0039520a2520000019780090480002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q5x27 : List Note := unpackNotes 44 582 72 83 579 582 0xd48cc06a6104604824048066ea52012e268000ac0900c90120d00392c2c9290000bc090000312000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q5x28 : List Note := unpackNotes 44 582 72 83 579 581 0x44a3f36a6100000006240000050335a58502e2680000003240d06800330692900000003009048000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q5x29 : List Note := unpackNotes 44 582 72 83 579 582 0xd4b0916a618c004824048066ea66042e268015800900c90120d0039516ad2900000065e0024120000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q5x30 : List Note := unpackNotes 44 582 72 83 579 582 0xd4cbf96a618c004824048066eaa2ccae268015800900c90120d00395c2b9290017800900003120000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q5x31 : List Note := unpackNotes 44 582 72 84 579 582 0xd4a2c53530c6002412024033752e138b89a005600240000a064809000018d00393720894800bc00480000c480000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q5x32 : List Note := unpackNotes 44 582 72 84 579 581 0x112e11ad4c20001200066b4dc792e2680000003240d068003a6ae94800000180024120000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q5x33 : List Note := unpackNotes 44 582 72 84 579 581 0x11371c6d4c20000000624000002819ad3a68ab89a000000c0000000503240d068004d21c948000012090000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q5x34 : List Note := unpackNotes 44 582 72 84 579 582 0x353a66cd4c318009000018901200005033754d1fab89a000000cac0048000140c90120d0039515ba9480000019780090480000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q5x35 : List Note := unpackNotes 44 582 72 84 579 582 0x354d1dcd4c208c090000189012000050337551596b89a0002b02403240483400e57c5325200017812000031200002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q5x36 : List Note := unpackNotes 44 582 72 85 579 582 0xd4a2af1a9863001209012019ba97c4a2e26801580090000140c9012000018d0039373c54a4005e002400003120000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q5x37 : List Note := unpackNotes 44 582 72 85 579 582 0xd4be215a984118120901200002819ba9b9d92e268000ac090000140c9012000018d00393cdc54a40002f02400003120000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q5x38 : List Note := unpackNotes 44 582 72 85 579 581 0x44dce91a98400024000cd69e6d9ae2680000003240d06800461714a400000003009048000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q5x39 : List Note := unpackNotes 44 582 72 85 579 582 0xd4f3691a9863001209012019baa30afae268015800900c90120d00395054e4a400000065e0024120000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q5x40 : List Note := unpackNotes 44 582 72 85 579 582 0xd518541a9841181209012019baa829e2e268000ac0900c90120d003953fb84a40002f02400003120000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q5x41 : List Note := unpackNotes 44 582 72 85 579 582 0xd5414b5a9841181209012019baa9fd32e268000ac090000140c9012000018d0039682364a40002f0241200c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q5x42 : List Note := unpackNotes 44 582 72 85 579 582 0xd54fe5da986300120901200002819bab4111ae26801580090000140c9012000018d00396c91b4a4005e002400003120000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q5x43 : List Note := unpackNotes 44 582 72 86 579 582 0x6a682156a61046048240480000503375364842e268000ac0900000a0648090000063400e4ebb509480005e048000031200000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q5x44 : List Note := unpackNotes 44 582 72 86 579 582 0x1a9b23e9a98411812090120000140cdd4ebb2ab89a0002b024000028192024000018d00393d5b42520001781209006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q5x45 : List Note := unpackNotes 44 582 72 86 579 582 0x1a9d761da98630012090120000140cdd4f56aab89a00560024000028192024000018d00394d8cb252002f001200000c4800002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q5x46 : List Note := unpackNotes 44 582 72 86 579 581 0x113d5a3b5308000480019ad4d8c22e2680000003240d0680060c11a520000001800241200000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q5x47 : List Note := unpackNotes 44 582 72 86 579 581 0x114d8bab53080000000624000000a066b583022b89a000000300000000503240d0680067e2a2520000048240000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q5x48 : List Note := unpackNotes 44 582 72 86 579 581 0x8b06009a98400024000000a066b59f884b89a0000000000a06481a0d000000186b9862520000048240000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q5x49 : List Note := unpackNotes 44 582 72 87 579 582 0x3533f0d1a986300120901200000a066ea6b97d2e26800000065600240000140c90120d003939a7f529000000065e00241200000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q5x50 : List Note := unpackNotes 44 582 72 87 579 582 0xd4d72ec6a618c0048000018901200000a066ea734f5ae268015800900c90120d00393fd40d290017800900000312000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q5x51 : List Note := unpackNotes 44 582 72 87 579 582 0xd4e69dc6a6104604824048066ea7fa78ae268000ac090000050324048000018d003941fde9290000bc090000031200000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q5x52 : List Note := unpackNotes 44 582 72 87 579 582 0x353fd389a984118120901200000a066ea83fb3ae268000ac090000050324048000018d00394da54d290000bc09048030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q5x53 : List Note := unpackNotes 44 582 72 87 579 582 0x3541fd65a986300120901200000a066ea9b4a02e26801580090000050324048000018d003955572d29001780090000031200000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q5x54 : List Note := unpackNotes 44 582 72 87 579 582 0x354da4c9a984118120901200000a066eaaaadc2e268000ac090000050324048000018d00395d97f5290000bc09000003120000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q5x55 : List Note := unpackNotes 44 582 72 87 579 582 0x355556a9a986300120901200000a066eabb2f52e26801580090000050324048000018d0039666e65290017800900000312000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q5x56 : List Note := unpackNotes 44 582 72 87 579 581 0x45765dc6a6100009000335accdc3ae2680000003240d068006982fd290000000600090480000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q5x57 : List Note := unpackNotes 44 582 72 87 579 582 0xd599b786a6104604824048066ead3056ae268000ac0900c90120d0039732bbd290000000032f02412000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q5x58 : List Note := unpackNotes 45 582 90 90 584 582 0x135b2c0a0ecb028366db4ef748d1cb0298aac6002412024000000cdd43995ba80000e26801580090000003240483400e43cfc028000052002f0012000000c4800000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q5x59 : List Note := unpackNotes 45 582 90 90 579 580 0x12c0a0ccb028366e9e4e8df96053155000000000c48000000140000033743cfbde80000e26800000000000c9068340007d7a8100000a4000000030009048000002800000600000048902d39000006420202000001400000308080808080808081800000302b71624000005d4400000281
private def o6q5x60 : List Note := unpackNotes 45 582 90 90 579 580 0x4b0283b2c0a0d9ba778725e5814c5540000000031200000005000000cdd0faf4720000389a000000030000000005000000c906834000902d2900000a4000012090000005000000c00000000000648adc579000006420202000001400000308080808080808081800000302dc06d4000005d4400000281
private def o6q5x61 : List Note := unpackNotes 45 582 90 90 579 580 0x258141d960506cdd3b5343f2c0a62aa0001200000005000000cdd12059c20000389a00000000000a000001920d0680000000c0adc56900000a4000012090000005000000c00000000000648b701a5000006420202000001400000308080808080808081800000302ef0a14000005d4400000281
private def o6q5x62 : List Note := unpackNotes 45 582 90 90 579 580 0x258141d960506cdd38fcee72c0a62aa0001200000005000000cdd15b8a3a0000389a00000000000a000001920d0680000000c0b7019500000a4000012090000005000000c00000000000648bbc275000006420202000001400000308080808080808081800000303162c64000005d4400000281
private def o6q5x63 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366da6a93cde5814c5563001209012000001400000337516e029a0000389a000000032b00120000014000003240483400e45de13280000520000000197800904800000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q5x64 : List Note := unpackNotes 45 582 90 90 579 580 0x258141d960506cdd34226172c0a62aa0001200000005000000cdd177843a0000389a000000030000000005000000c906834000c58af900000a4000000030009048000002800000600000048ead229000006420202000001400000308080808080808081800000303f143b4000005d4400000281
private def o6q5x65 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36d338a46f2c0a62ab18009000000624048000005000000cdd462c55880000e26801580090000003240483400e475690e80000520000000197800904800000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q5x66 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b36d32513472c0a62aa08c090480900000033751d5a3aa0000389a0002b024000000c90120d00391f8a19a00001480005e04800000312000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q5x67 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36d2da85072c0a62aa08c090480900000033751f8a10a0000389a0002b0240000028000006480900000063400e48dcfd68000052000178120900000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q5x68 : List Note := unpackNotes 45 582 90 90 579 580 0x12c0a0ccb028366e95bc3cf960531550000900000000cdd2373eca0000389a00000000000a000001920000006683400122382900000a40000000018090480000028000006000000492fc15900000642020200000140000030808080808080808180000030513c294000005d4400000281
private def o6q5x69 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9b693c74f39605315504604824048000005000000cdd4911bee80000e268000ac09000000a000001920000006120d003925f829a00001480000000032f02412000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q5x70 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb49aee3bcb0298aac6002412024000000cdd497e08280000e26801580090000003240483400e4a278428000052002f0012000000c4800000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q5x71 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb49429a9cb0298aa82302412024000000cdd4a2781e80000e268000ac09000000a000001920240000018d00392c5c5ba00001480005e04800000312000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q5x72 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366da44c906e5814c556300120901200000140000033752c5c5220000389a005600240000028000006480900000063400e4bd55ae8000052002f0012000000c4800000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q5x73 : List Note := unpackNotes 45 582 90 90 579 580 0x4b0283b2c0a0d9ba3d4c70e5814c5540002400000003374bd558a80000e26800000000000c90683400193a0e100000a4000000030009048000002800000600000049a4f0a5000006420202000001400000308080808080808081800000306ffc6c4000005d4400000281
private def o6q5x74 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb46eb4a1cb0298aac6002412024000000cdd4c9d04c80000e26801580090000003240483400e4d2784c80000520000000197800904800000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q5x75 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36d188e77f2c0a62aa08c09048090000003375349e0a20000389a0002b024000000c90120d003937fe32200001480005e04800000312000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q5x76 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36d166480f2c0a62ab1800904809000000337537fe2920000389a005600240000028000006480900000063400e4f2f8f28000052002f0012000000c4800000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q5x77 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9b6898230f9605315504604824048000005000000cdd4f2f8cc80000e268000ac09000000a000001920240000018d00393f3a7ba00001480005e04800000312000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q5x78 : List Note := unpackNotes 45 582 90 90 579 580 0x4b0283b2c0a0d9ba1c88aee5814c5540002400000003374fce9ca80000e26800000000000c906834002236ac100000a400000000180904800000280000060000004a5af3350000064202020000014000003080808080808080818000003099a2e44000005d4400000281
private def o6q5x79 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb42f2061cb0298aa82302412024000000cdd511b53c80000e268000ac09000000a000001920000006120d00394b5e65200001480000000032f02412000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q5x80 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb41a54efcb0298aac6002412024000000cdd52d797080000e26801580090000003240483400e53345b88000052002f0012000000c4800000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q5x81 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb4016f44cb0298aa82302412024000000cdd533459480000e268000ac09000000a000001920240000018d0039546183a00001480005e04800000312000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q5x82 : List Note := unpackNotes 45 582 90 90 579 580 0x4b028332c0a0d9ba039db565814c55400024000000033755185ea80000e26800000000000c906834002afaa2900000a400000000180904800000280000060000004ad6947100000642020200000140000030808080808080808180000030bc5b3c4000005d4400000281
private def o6q5x83 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cdb4257bbecb0298aac6002412024000000cdd557d4f080000e26801580090000003240483400e56b4a3280000520000000197800904800000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q5x84 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36d0af2b132c0a62aa08c090480900000033755ad283a0000389a0002b024000000c90120d00395e2d9a200001480005e04800000312000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q5x85 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366da1f9ff165814c556300120901200000066eabc5b2240000713430744a40c1d1272b00120000014000003240480000031a0072c6c5164000029094db9e82536e765e0024000001890000005000000c00000055aaa37a800003204bb71b081976e36300000014000003020083bee2d01077dc56020080200982db8501305b7060200b738bc1000001750400000281
private def o6q5x86 : List Note := unpackNotes 44 582 90 90 580 580 0x2581419960506cdd132b06b2c0a62aa00012000000019bac6c5044000071344a6dcf4129b73b0000000001920d068006aa8dca00001485db8d84176e3630009048000002800000600060b6e14182db83012dce2ec40000190ac03fe905601ff382000001400000308b42f99043469518272721e41340b09e0874cd1b04050496a482824b51c300000062782fa9100000175
private def o6q5x87 : List Note := unpackNotes 43 582 90 91 580 580 0x960506658141b37430bfef65814c55400000000189000000014000003374d551a74000071342edc6c205db8d8c000000000a000001920d182db851a182db83003738ba100000a42c03fe905807fce001685f3248b07aea890d02c25800000603a668d8010496a482092d470000000612e814d40000190c9cc1a19122049331600000184681613c10d35d5f04a315c74114871d3045ad06bc103cd3f704cf1d75411aaa2c704352e11c12deb33500000175
private def o6q5x88 : List Note := unpackNotes 38 582 90 91 580 582 0x124b028332c0a0d9b687e9924cb0298aa823024000000c48090000005000000cdd4dce2d74000071344125a920824b51c000000195812000000a0000019202485495b468681613c03a668d9a9c4cfce800005219e3aea81aaa2c701a9708e560e695820730686448092662c0000030681613c069aeaf828c571d0290e3a605ad06bc555922db400001903269e0234000003341925a1b1e241d04eb8ce3410d35d5f019450b8ea24116b41af011c3703900000175
private def o6q5x89 : List Note := unpackNotes 33 582 90 92 581 582 0x912c0a0ccb028366da11b7709960531558c02092d490910496a5890120000005000000cdd4cf44da20000389a2f75d94845137559580f34fdc0cf1d754244feb61600000192039a56084869e022468340b09e01a6babe5a7493f4500000a41a473cf15c4ae03cd3f71d19e3aea8b8653d52c4b20734ac5000000c98681613c543eb9b6a0219da1650f1dd65bf8069aeaf86c56de8804000015941485e8d628d041a6babe0212b8be900000175
private def o6q5x90 : List Note := unpackNotes 30 583 90 26 581 582 0x249605064b0283636d26918c12c0a6295069aeaf2328c571c12567670424079a7ec242f46b2000000637175484f40000388d29f4e380eb78d14069aeaf2728c571c073cf14800000624079a7ec2469e022068526a4e0276b6c642d656bb80000290e27165dc241a6babc1462b8e010e4d69212081e69f9000000c08a4d49c01052744c020adf2880434327d8593b5b630d8d86432c00000ce9
private def o6q5x91 : List Note := unpackNotes 30 583 93 28 583 582 0x47bd283bb6e19d8a652803cd3f603152ee0258141b1a685be8d084b0298a54069aeaf01462b8e00e79e2b090079a7ec034f0118000000634d1616a01000001c46da29f4e382719dd3d78034d75780a315c7003935a38000000c4803cd3f61a0f98b640d01a193ec04ed6d8c0f2e5a1000000520404e4d2a12081a6babc0428c571c0204ca029090403cd3f200000030206864fb010149d130089035533c0904276b6c602250e600000000ce9
private def o6q5x92 : List Note := unpackNotes 25 583 64 28 580 70 0x6a68c93d5873b8b3128a1462b8e001202601e609b0948d1b685be8d0826c25388ac60fae6da000a29f4e3800123a5565f001228518ae380048243550c046f25808c36381a1c9ad08d580098c1f5cdb400a453e9c70007c66046f6022450a315c700090358512800d140d0c9f60014052744c003648ff699050681f5cdb40048358512800d486ee34a008948830413800d00a4e89800076283b0669
private def o6q5x93 : List Note := unpackNotes 22 584 93 28 581 582 0xd4abf020e19d8a64940fae6da0901300f30960506c3691464a5509605314540293a261f12a04c201ad08d58240fae6da090486aa18000000c36d2e5e875000001c4347144327b8240293a2602540984171726f638000000c240fae6da006b0a2506a2108579a0b01548838688ff699000000521a080a4e898040d6144a0d06214408a8000001581
private def o6q5x94 : List Note := unpackNotes 19 584 93 28 581 581 0x22957e041c33b14c9281f5cdb401366990258141b0d4885d87204b0298a2a0149d13012a04c201726f648240fae6da006b0a23000000186e4a61a5d000000710d5884cc854120149d130912a04c20315f89d38000000c240fae6da020390ed6068406d7ec604055220e0625401d70000003d9d
private def o6q5x95 : List Note := unpackNotes 19 584 93 28 579 70 0x3510c671b86762992514052744c1209b34c812c0a0d86d233cd9aa12c0a628a8a02a91071f0c12e6802884cc85412280a4e898240d6144600000030d54c04ff3800000710d06fd9b9c12015488380c12e6800f6b3798000000c240293a2600390ed60682ed7d7801652e8a02f52dac000003d9d
private def o6q5x96 : List Note := unpackNotes 19 584 93 28 579 69 0x22886338dc33b14c9294052744c14181ffd0258141b0d48c5c3a284b0298a2a50154883850c12e68050f6b37a824a0293a260a0390ed8000000186b4a71370000000710d06666f1c12015488380c12e6800a4a6fb8000000c240293a260065747c068100e9f401652e8a02f52dac000003d9d
private def o6q5x97 : List Note := unpackNotes 17 584 64 28 580 69 0x4510c671ac39dc5984a50149d13000a16518e409b0948d0d489cbd63826c2538854a02a91070014304b9a0002852537e40024a0293a2600140cae8fc021ad2340e6f1c0681eb05960012015488380120cae8fc021a0149d13001202ad5a800220594ba280017a96d61e9d
private def o6q5x98 : List Note := unpackNotes 15 584 64 28 580 70 0x35064d0bec39dc5984a280aa441c0048594639026c252343611a7637d04d84a710a8a0b29745002e12e91a2000a0f582cb000914055220e00140cae8fc021a8ca2735bf1c0a81652e8a000195d1f8043402a910700240fa93e8005409ec56a1e9d
private def o6q5x99 : List Note := unpackNotes 12 584 64 28 580 4 0x19064d0bec39dc5984a412e91a2002002fd8e826c2523437069d8df4136129c42a40a68b64000062107f800e2a855d10009809748d1000c1e75c56021a844e6b7e38150904d22c701110d0b2d95c1eb5
private def o6q5x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1af54c442c39dc5984a50a68b64002402fd8e826c2523436a8933c54136129c42a033ba72000400ef000072204f930009485345b200061e75c56021a599129de86c4a02ad31e1eb5
private def o6q5x101 : List Note := unpackNotes 10 584 93 27 580 69 0x45ea988870cec5324a50a68b640a070b7c0258141b0d4a0e9c42096053145406774e40400ef0018f9f4f6824a14d16c801d9524c00000061a9814c5a800000a9d9
private def o6q5x102 : List Note := unpackNotes 10 584 93 27 579 69 0x8bd53110e19d8a6494a14d16c8142d6d5e04b028361a539fdeec12c0a628a80cee9c80801de00176905504829a2d9002250af8000000c346b6ac1000000a9d9
private def o6q5x103 : List Note := unpackNotes 10 584 93 27 579 68 0xd737912fc33b14c92a819dd391216b6af0258141b0dd47bb35412c0a628a80d5240c046b5670103bf630480cee9c802250af8000000c346b6ac1000000a9d9
private def o6q5x104 : List Note := unpackNotes 10 584 93 27 579 69 0x8b9bc897e19d8a6494a06774e41439da2b04b028361a544a002012c0a628a80d5240c046b56700d20c2f0480cee9c803614430000000c344f1b1dc00000a9d9
private def o6q5x105 : List Note := unpackNotes 9 584 93 27 580 69 0x11737912fc33b14c92940cee9c828cc19490960506c34a7326c7425814c51501aa481808d6ace0042849209019dd39094686f1c00000a5e5
private def o6q5x106 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa06a920648cc19490960506c36553c5fa84b0298a2a182273d0048ceb0011f04b012035490304686f1c00000a5e5
private def o6q5x107 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa048ceb0489f411b0960506c35553c5fa84b0298a2a12876e101530410025c277c12024675803b50e6400000a5e5
private def o6q5x108 : List Note := unpackNotes 8 584 93 27 580 68 0x35606bdff0cec5324aa250edc2489f411b0960506c3666b9bfa10960531464146b86202d751681212876e103b50e6400000a5e5
private def o6q5x109 : List Note := unpackNotes 8 584 93 27 579 68 0x4ac0d7bfe19d8a6495428d70c490b9678612c0a0d86aafc4cf9096053146407d66da00cfbc64120a35c3102aad90400000a5e5
private def o6q5x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5f1
private def o6q5x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452f1
private def o6q5x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad30d
private def o6q5x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad30d
private def o6q5x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad30d
private def o6q5x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad30d
private def o6q5x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad30d
private def o6q5x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad30d
private def o6q5x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad30d
private def o6q5x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad30d
private def o6q5x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad30d
private def o6q5x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad30d
private def o6q5x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad30d
private def o6q5x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad30d
private def o6q5x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad30d
private def o6q5x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad30d
private def o6q5x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d19
private def o6q5x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d19
private def o6q5x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d19
private def o6q5x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d19
private def o6q5x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a68c
private def o6q5x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2a0
def plan6q5 : List Round := [(10,o6q5x0),(61,o6q5x1),(119,o6q5x2),(348,o6q5x3),(543,o6q5x4),(1166,o6q5x5),(2947,o6q5x6),(3848,o6q5x7),(7809,o6q5x8),(11774,o6q5x9),(14245,o6q5x10),(20332,o6q5x11),(32877,o6q5x12),(50489,o6q5x13),(57691,o6q5x14),(83963,o6q5x15),(105882,o6q5x16),(118326,o6q5x17),(162292,o6q5x18),(197743,o6q5x19),(261426,o6q5x20),(368872,o6q5x21),(433585,o6q5x22),(468962,o6q5x23),(546165,o6q5x24),(588159,o6q5x25),(679364,o6q5x26),(1083936,o6q5x27),(1227083,o6q5x28),(1467814,o6q5x29),(1555421,o6q5x30),(2053685,o6q5x31),(2166190,o6q5x32),(2531555,o6q5x33),(2941299,o6q5x34),(3240818,o6q5x35),(3732271,o6q5x36),(4277607,o6q5x37),(4472013,o6q5x38),(5545264,o6q5x39),(5781200,o6q5x40),(6275577,o6q5x41),(6534330,o6q5x42),(8258831,o6q5x43),(10304056,o6q5x44),(11063491,o6q5x45),(11458577,o6q5x46),(12280398,o6q5x47),(13595036,o6q5x48),(14055844,o6q5x49),(16538025,o6q5x50),(18176960,o6q5x51),(19934794,o6q5x52),(21817143,o6q5x53),(22473252,o6q5x54),(24530581,o6q5x55),(25978498,o6q5x56),(26726033,o6q5x57),(30708545,o6q5x58),(37011975,o6q5x59),(38978966,o6q5x60),(39991354,o6q5x61),(42075163,o6q5x62),(50015053,o6q5x63),(53741324,o6q5x64),(60409697,o6q5x65),(61814515,o6q5x66),(64697512,o6q5x67),(69209634,o6q5x68),(75588028,o6q5x69),(80653661,o6q5x70),(85969737,o6q5x71),(89656928,o6q5x72),(95408521,o6q5x73),(103502487,o6q5x74),(107737340,o6q5x75),(116595554,o6q5x76),(128423603,o6q5x77),(130893217,o6q5x78),(143779788,o6q5x79),(146467188,o6q5x80),(154755766,o6q5x81),(160473625,o6q5x82),(169345680,o6q5x83),(181741270,o6q5x84),(188188231,o6q5x85),(191475284,o6q5x86),(198178383,o6q5x87),(219346552,o6q5x88),(234371394,o6q5x89),(242166869,o6q5x90),(258339575,o6q5x91),(266723142,o6q5x92),(279679019,o6q5x93),(307000902,o6q5x94),(311742141,o6q5x95),(356925699,o6q5x96),(373025107,o6q5x97),(401060175,o6q5x98),(418622279,o6q5x99),(436754938,o6q5x100),(442928057,o6q5x101),(461840496,o6q5x102),(494699149,o6q5x103),(515237580,o6q5x104),(536408990,o6q5x105),(543609010,o6q5x106),(565644440,o6q5x107),(588343089,o6q5x108),(603850478,o6q5x109),(611718133,o6q5x110),(660550758,o6q5x111),(703429984,o6q5x112),(712250315,o6q5x113),(730139562,o6q5x114),(757602647,o6q5x115),(785833279,o6q5x116),(795416501,o6q5x117),(854769496,o6q5x118),(875272801,o6q5x119),(906716613,o6q5x120),(949950439,o6q5x121),(1006145595,o6q5x122),(1052867449,o6q5x123),(1113536148,o6q5x124),(1163928766,o6q5x125),(1202831123,o6q5x126),(1242700611,o6q5x127),(1269825410,o6q5x128),(1325404700,o6q5x129),(1368271485,o6q5x130),(1397421386,o6q5x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q5x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q5x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q5x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q5x3 : List Note := unpackNotes 41 582 71 71 583 582 0xb40e3dac8080117810de0c710a0c0200400801002004008e759352002f0000005060000002a226408060601418100401004010040100401005942ea08281
private def o71q5x4 : List Note := unpackNotes 44 582 72 72 584 582 0xb4067ea4d008008bc0400400400428c0c528281802002002002399f5771001780c000a06000000001c852002f00006000503000000150959192430182505039410042694175
private def o71q5x5 : List Note := unpackNotes 44 584 73 73 584 582 0xa406bf6531008008008bc040040040040040042bc2c4030047356935680005e00000300280c00001c88e710000bc00280c00000180001d0d248a434058481200c34b7fa1581
private def o71q5x6 : List Note := unpackNotes 44 584 74 75 584 582 0x2901707c690abc2c4018022f010010010010010010010010011cd59535a40002f0000000000060721065680005e0000000a0180000151d0da3a00481200303b5843da5
private def o71q5x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb48000000000000001401801d03f15a3a00480280309000c0ecca8a9d9
private def o71q5x8 : List Note := unpackNotes 44 585 76 77 584 582 0xa4052b72ca11008008008bc042bc2c4006008008008008008008e6ac91694a0000301780000280180000000e436739100002801817800600000000003a07b8b480018592825000a006346649a2a309
private def o71q5x9 : List Note := unpackNotes 44 585 76 77 584 582 0x5202e1fe251a8040040045e0200200200200215e162003004004735694f9690000bc00000c00000007223da5280005e00000a00600003000001d0918f9c88240028018b09012000c34c7e2256b55
private def o71q5x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c0222a21992942a004800a003048001825b294c837d
private def o71q5x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff714800000000000000500180006002a23dd2d2150024002800c12000304b01d55c3b1
private def o71q5x12 : List Note := unpackNotes 44 585 78 79 584 579 0x14eff3c28a40200215e16200140030040040040040040040040042acc2fb0ea00000005000c0000000030000043ed125000140030000000000000006002a36dce290a80120240006096f4ca883e5
private def o71q5x13 : List Note := unpackNotes 44 586 78 80 584 582 0x2d013ca7f2c41d008008bebc000c5880028006008008008008008008008008e6ac9dce789001780000a0018000000000000672184761d4000180bc00005000c00000000008908859a24210801201200018198d2189a60d
private def o71q5x14 : List Note := unpackNotes 44 586 79 80 584 582 0x5a028a9f156411008008bc040040042bc000c588002800300400400400400473567936f2d400000cbc0000500060000000000e44ebe9e24005e000018000000000190c01987500006164a000a000c2501a3382aace2641
private def o71q5x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001d09138ba7890240584800140018120000c34c61ba32fe68d
private def o71q5x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006011151e1fbcb105400900900006096cb23cdf6b5
private def o71q5x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006002a44eb455d054009000280018120000c12edc66c0b6e9
private def o71q5x18 : List Note := unpackNotes 44 586 80 82 584 579 0x26185e188852010010af0b100014000c010010010010010010010010ab2389e38f4000000014000c0000000006000007f1f7f4900002800180000000000000006002a323db27682a004804800018258d357d6071d
private def o71q5x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c000000000001800a8fda67f450540090090000304b5ecad69b751
private def o71q5x20 : List Note := unpackNotes 44 586 81 82 584 582 0x52029d17ce8e419008008578bec40003004004004004004004004004735676cdbb6c40002f0000a000300000000007230bad862a00000180bc00028000c0000000000a9291b968e390940090090000302bbc44f66c775
private def o71q5x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c00003000000000321230a8cc31502400006164a000140003094068aca5a999fa7a9
private def o71q5x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c000000000300003a1a3b4fcedb10340584800050000c09000018696debbdcabe7f5
private def o71q5x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c2000000000000050000600001800001a4e72c9d1e80d00240002800030120000305bcc6e60c52c29
private def o71q5x24 : List Note := unpackNotes 44 587 83 84 584 582 0x29012906b520ea0855e16200006008bc0400400400400400400400400473564672e8ceb4000001400018178000000000000180e4411f6824940002f000000000000050000602a3a375e66ed840e80120000a0000c0480000607621fd6a96ec4d
private def o71q5x25 : List Note := unpackNotes 44 587 83 84 584 579 0x96171ac2ed042010010000300200215e1620000a0000c010010010010010010ab29063520f2000000a0000c0000000000000018008ce0d19d680000028000300000000000001d208b74124a07400900480000607663e27871ac81
private def o71q5x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e00003000000000000e88ccfc8ceb45928000280001825002401248ad5b76c8baccad
private def o71q5x27 : List Note := unpackNotes 44 587 84 84 584 582 0x1480a8b63a8b688020020022f010010010010af0b10000180200200239ab33077330910000bc0000030000050000300000001c8b0b1cb0bc40002f0000000a0000600000c00000032290072907900120000a00006024b00001889aecd0ada580d01
private def o71q5x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce661220000000000050000300000300000000b09fcb0bc400480240000183586640eedb8d35
private def o71q5x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc0000000000014000060000060008888cc07c661220440090000280000c048000030534edc584f30d5d
private def o71q5x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000088e94598ca2da20740090000280000c0480000303b90ab99e776d85
private def o71q5x31 : List Note := unpackNotes 45 587 85 85 584 582 0x2d014d22ba691840a8040045e0200215e00003162000050000180200200200200200239ab3a6b59d361400000c05e0000280000c00000000000e46e40b3721a800bc00003000000000000e8b84de5c2dd0372cb4201a78ce5967c064009004922bd9849c72dcdb1
private def o71q5x32 : List Note := unpackNotes 45 587 85 86 584 579 0x94571ea2b9902a0100100100100100000c0080085985a80000a000030040040042bc9a44b4d232800000c000000000050000180000000074d5b3a6c28000000030000000000001b8f1cdc86a06b2cb4201a1965967c06400900486620105f544ade5
private def o71q5x33 : List Note := unpackNotes 45 587 86 86 584 579 0x4be2b32f8af40a8040040040040040000300200216616a0000280000600800800857945706515ce800000c00000000000000a00001800004d21d9348ca00000000c00000001400003000000000e9a2e3a6c281acb2d280000603432cb2cf80c80120090ccdff1b2c664e19
private def o71q5x34 : List Note := unpackNotes 46 587 86 86 584 582 0x16809b9e5e6e79c809008008bc040040040040042cc0000316a00002800006008008008e6bcbe2a72f8b04005e0000006000000000028000060001c8a2b7328ae74005e0000000018000000028000060000e89a3f3269194090049e00000c5544afa87849e609e000018090cb2cb3e03268cdb028b66d24e4d
private def o71q5x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c00291128acaca2b9d02298024012000006144afa8093cc13c00003012492b35cfbb3f54e89
private def o71q5x36 : List Note := unpackNotes 46 587 87 86 584 582 0x2d0146177c8c2f48210085b8000065f7200002800003004004004004004004004004004736679b918f373900178000000000000003000001400001b91b9e26373cf4005e0000000000005000006000128d834d17c5824c659659f01900240000500000602400000c2895f509214761e605520eb9
private def o71q5x37 : List Note := unpackNotes 46 587 87 87 584 582 0x2901282aa6505574088040040045e0216e172000006008008008008008008e6cc8c2e99185ed00000006000001400001af00000000000e43cdc3c79b9c80005e000006000000000000002800003421b9d96373cf40000030512bea26123cc14c0243265966c00001819022430a84266467eeed
private def o71q5x38 : List Note := unpackNotes 47 587 87 87 584 580 0x94fefb29fe0a0440200200200200200200000c0080085b85c80000500000600800859941547282ac20000000c000000000500000600000000230b864617b4000000014000018000006000000000003cdb1c79b9c80000060a257d4048f3053009d155c940202ae8f5f3e0043274366d2e18f21
private def o71q5x39 : List Note := unpackNotes 47 587 87 86 584 582 0xb405a08f33411fa008008bc040040040040040042ec0000317a00002800003004004736ea7f7794ff09001780000000c000000000050000060039282a6e505584005e0000000028000030000018000000948c2bd9185ed01709000014000018090000030a257d4049e60a601215b92804054d2133cbf74c9b4f51
private def o71q5x40 : List Note := unpackNotes 47 587 87 87 584 582 0x14809b248736491a0a4020020022f010010010010010010010010bb1c8d04739a08fd0000bc000000000006000001400001800e453fb7ca7f8480005e0000000000002800003000000c05a22ce6ac4a0ab08115d1ebe7c0024000028000030120000030512bea02479829804924b136e97d8ca8f89
private def o71q5x41 : List Note := unpackNotes 48 587 88 87 584 582 0xa404ebb5d8ebb628190080085d8bef4000006008008008008008008008008e6dcd923d8d924880005e00000000001c8d04698d047e800000030178000000000000a000006002913975914ff0902479829804ae2ab928040548f5f3e01562b09d0000031ec5612e000000c34873d156c79756fb9
private def o71q5x42 : List Note := unpackNotes 50 587 88 87 584 582 0x16809eadbb1eadc501a01001178080080080085f80000318200001400000c010010010011cdd9d76af1d76c9001780000180000050000030000000000723648ce364922002f00000000c0000000012a454068d047e8c5612e000000c6ca257d48516cbc46d538d0c754944145c452037f80000181123d7cf8044978a8b4d216d8fed
private def o71q5x43 : List Note := unpackNotes 50 588 88 87 584 582 0x29014d8ce64d8cf2062010010011780800800800800800863864800000c011ce19eadaf1eadc90000bc000000001800000500000300000723aed3e3aed92000178000028000018000000000060000c425645c08d924880491ebe7c046c5613218ac25c00000182895f508b65e21538d0c292882889a925849be36a9829
private def o71q5x44 : List Note := unpackNotes 50 588 88 87 584 582 0x5202c1829cc182c40858e1920000030045e0200200200200200200200200239c34d8cce4d8cfa00017800000000000000c0e47ab67c7ab7240002f00000000005000003000006a0821763aed922928829188a406ff00000301123d7cf8031584c862b09700000060a257d422d9788696a50229d95b39855
private def o71q5x45 : List Note := unpackNotes 50 588 88 88 584 582 0xb404cfc5bccfc5e4054020022f010010c700000319200000a000006008008008008008008e70cc1826cc182d40000018000002800001af0000000000007226c65326c67d0017800000c00000000000000280000181687ab56c7ab724144afa822d978919538d0c14944140892037f80000180888f5f3e0062b099062b097112da9c5bdf6d1fd889
private def o71q5x46 : List Note := unpackNotes 51 588 89 88 584 581 0x26b989635cc55015008008008008008000018010010c70c900000500000180200200218667e2c633f17d000000600000000000a000003000000001830458c182d400000014000006000000c0000000000004d8c1e26c67d0512bea08b65e20a9c6860a4a20a642515c7d40133096978f700488f5f3e0062b09d000001862b09705b81c89b157fc18bd
private def o71q5x47 : List Note := unpackNotes 51 588 89 88 584 579 0x273501e39a819015008008008008008000018010010cb0cd00000500000180200200218e6b987e35cc5900000060000000000000014000006000019f8a98cfc5f4000000006000000002800000c0000000060c08e3060b50512bea08b65ea0000030a9c6860a4a20a02515c7d4012096978f700488f5f3e0062b099062b097063a78bdb3c46398f1
private def o71q5x48 : List Note := unpackNotes 51 588 89 88 584 579 0x27fa84e3fd431015008008008008008000018010010cb0cd00000500000180200200218e73500639a81d0000006000000000000001400000600001ae6178d7316400000000600000000000050000018000067e21e33f17d0512bea08b65e20a9c6860a4a20a02515c7e4000006012096978f700488f5f3e0062b099062b097063c672db6ca6e9925
private def o71q5x49 : List Note := unpackNotes 52 588 89 88 584 582 0x2d0141fe0320ff068048040045e02002002002002196000006334000014000006008008008e71cff506c7fa86a002f0000000c0000000000140000060001c8e69fcc73503a002f00000000030000000014000006000188d72f9c6b98b218ac26418ac25c9c0000060512bea08b65e20a9c6860a4a20a3a7cfa5d171bc431800000c096978f700488f5f3e2263e28c03a09861959
private def o71q5x50 : List Note := unpackNotes 52 588 89 87 584 582 0xb4066d2b393695b40c4020022f010010010010010010010010cf00000634400002800000dce5c1fdf720ff08800bc0000000000c000000140000060001c9fea058ff50d4005e000000000000030000e424703fa8e6a0740248f5f3e56062b0990c5612e000000c144afa845b2f10a9c67e00000314944143e7d2e83788670d35afed0bd664b598d
private def o71q5x51 : List Note := unpackNotes 52 588 90 88 584 582 0x1480aaaba38aaaea2042cf0d10000006008bc0400400400400400400400400473969b4ab626d2b880005e000000000000006000000a000001b920fef3883fc2200017800000000000a00000180006a266e270ff50d429288283e7d2e81bc4339584b4bc7b802447af9f0031584c83158498000006000000c0a257d4116cbc454d6da15c6100ccd9c1
private def o71q5x52 : List Note := unpackNotes 52 588 90 88 584 582 0x29015d980f1766064044020020022f010cf0d10000006008008008008008008e72d555cec55575500000000605e00000000001c936951c4da5710000bc00000600000000000000140000036a41fd9f107f8440000018144afa822d978959538d0c14944141f3e9740de219c04b4bc79800000601223d7cf8018ac26454d77f86864fe0fd9f5
private def o71q5x53 : List Note := unpackNotes 54 588 90 89 584 582 0xb404ccdcfe3337448020022f010010010010010010cf0000018d10000028000006008008e72cbb30062ecc0e800bc00000000c000000a00000180000000e455572b1555d540000000a000001af00000000000c0000006a26d27f89b4ae20062b0992b18ac25c000000602895f5022d97881538d0c0a4a20a07cfa5d01bc4338a929451a1e7f0dbf80000064508f265107f84409885982c64fe0f9a25
private def o71q5x54 : List Note := unpackNotes 55 588 90 88 584 582 0x29016983171a60c740a4020020022f010010010010010010010010d71c999b9cc666e890000bc0000000000030000005000000c00725d97f317660740002f00000000a00000180000000000301ca4d687455575506f10ce12945220000018fe1b832f23d7cf8018ac26418ac25c000000c0a257d4116cbc41538d0c149441454576510044da5710150a65b940494513b8691df05a45
private def o71q5x55 : List Note := unpackNotes 55 588 90 89 584 582 0x2d013995eb8e657c203a0100117ed800000c6e800001400000300400400400400400400400473ae69830b1a60c84005e00000000000000000ce4666e5b199ba24000000c05e000000000000005000000c007208589a8bb303a0a9c68605251052f1f3e97406f10ce094a28d07f0dbf800000608f5f3e0031584c818ac25c000000602895f511218a59688aaaea20420a65b940e8e75546df8475a6d
private def o71q5x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d3064200000060000000000000000fb59233374482a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e0031584c818ac24c00000300000030144afa9a2b6feb351766074054424231032000001804b8ea028602996e50125702a90048827c3ee08886d55e734dbc5a95
private def o71q5x57 : List Note := unpackNotes 60 588 90 89 584 582 0x29013ebd4d8faf54a01a010010011780800875876800000300400400400400473ce79f8131e7e0b40000000032f00000000028000006000000723995dd8e657ca00017800000a00000180000018000000003901b485c698321062b097000000180a257d4bc45b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e02509d6658c8ccdd1201204f87dc0a8b9280402ab86f10ce0242310320000018048750143014cb72868e9f962d79273ddac5
private def o71q5x58 : List Note := unpackNotes 60 588 90 88 584 582 0x5a03205a8e4816a681a8040045e020020020020020020021de0000063c400001400000300473d6faf51e3ebd54800bc000000000c0000014000003000000393cfc018f3f05a002f000000000028000006000000c00000e456f7a63995f2847af9f01798ac26418ac24c00000300000060512bea08b65e20a9c6860a4a20a0f9f4ba06f10ce129451a425853151a60c843a80a1814cb728b84ab8154802413e1f702a5c94020150de219c4495b8d4d7f8e261afd
private def o71q5x59 : List Note := unpackNotes 61 588 91 88 584 580 0x1df5b8b0e2b716340d5e200000a000000c010010010010010010010010010000030020021d7205a6e240b544000000000000c000000000014000001803ebd3f87d7aa900000000000002800000300000060000006490361e7e0b423d7cf8018ac26418ac25c000000c0a257d4116cbd4000001854e343052510507cfa5d0378867094a28d04eaa510e657ca1d4050c0a65b9404ab8156800000300904f87dcd47e4f08e22c2ffbe0110de219c12d93bd0c626581b31
private def o71q5x60 : List Note := unpackNotes 64 588 91 89 584 581 0x3cd6e03662dc06e40d5ea000005000000600800800800800800800800800800000c00800877ab715dc56e2c880000028000003000000000003000000001205a4e240b544000000000000001800000000500000060035ca970faf55208f5f3e0031584c818ac25c000000602895f5022d97a8000003054e343029288281f3e97406f10ce094a28d023ef04879f82d0750143014cb729943414e4996c051e013e1f7047e4f08d0d2dcd2e800000300d397a346e037886705aeb268125203b96cd59161b61
private def o71q5x61 : List Note := unpackNotes 66 588 91 89 585 581 0xff5de1418bbc28903540400000a000000c0080040020010008004002001000800000c0040020fb5b80d18b701bd00000050000006000000000006000000002b7159c56e2c88000002800000300000000000000c00000090fa7e240b54411ebe7c0062b099031584b8000000c0512bea045b2f102a71a1814944140f9f4ba03788630000006129451a0445b8d0faf5520ea028602996e5086829c82d80a3c027c3ee08fc9e12a3e7d3080000030401494f1e100b5982f468dc06f10ce0b5d64d0314120c6d4f8989b95
private def o71q5x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f4000001400000180000000000000600000066157f15b8b2208f5f36000000c00c56132062b097000000180a257d408b65e2054e343029288281f3e97406f10ce094a28d018d4728902d510750143014cb72843414e416c051e013e1f7047e4f081f3e974002929e02016b305e8d1b80de218c00000185aeb26816b10a4b43ebd5281690de219c2091ed8a0d4f8989b99
private def o71q5x63 : List Note := unpackNotes 71 588 91 89 585 582 0x16c3dd5a4763ab49040a51100000280000030022f00800400200100080040020010008004730b62c5858c58b210000005000000605e000000000000060000e4bbc263177851a000000a000000c0bc000000000000000301c8635f6a2dc06f40de218c00000184a5146979fc3706047af9f0018ac2640c5612e00000030144afa8116cbc40a9c68605251053945095e456e2c881bc43180000030b5d64d2f29138dc0ea028602996e5086829c82d80a3c027c3ee08fc9e103e7d2e8005253c0402d66223955188902d51037886700d219058803410a65b94042a2e4a0100a82150803a4dcd0429bd1
private def o71q5x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c5908000002800000300000000000000000180059ddca2ef0a340de218c00000184a514683f86e0c08f5f3e0031584c818ac25c000000602895f5022d97881538d0c0a4a20a10ae94d16e037a06f10c6000000c2d759341489c6e0750143014cb72843414e416c051e013e1f7047e4f081f3e974002929e02016b302a88f88adc59103788630000006896bac9a04024ba9163a80a180a65b940545c94020150a96e020404ea0902191144f0e5d3179bfd
private def o71q5x65 : List Note := unpackNotes 78 588 91 90 585 582 0x2d00a373f8e46e7f44074010008be56000001896800000a000000c00800400200100080040020011cc9cfc50df1f8a1ea002f0000000500000060000000000000006723ab485c7569228000000302f0000000000007215d073c62c59081538cfc00000181494414bc3e7d2e806f10ce04a514681fc3706023d7cf80062b099018ac25c000000300a257d4e513e1b48bbc28d000a4a580000030100b59978bd1a3700de219c0b5d64d029138dc075014300a65b9410d053902d80a3c013e1f7023f2784a48574a68b701bd02a5b82800000300275048f8bd1a3700de219c0b5d64d00092ea4075014300a65b94441270f20480241027c3ee020805acc04523531e8f0af705c31
private def o71q5x66 : List Note := unpackNotes 82 588 91 90 585 583 0xa402911c21922384d00d0040020010bc0200109b84e4000000c0080040020010008733346e7eec8dcfea800000000317800000500000060000000000723f1432c7e287a80002f000000a000000c00000060000000007222084ec756922818ac24c0000018000000c02895f517845b2f101538d0c052510501f3e974037886702528a340fe1b83011ebe7c03940762223162c8416c0516000000c027c3ee047e4f08bc3e7d2e8002929e0100b59817a346e01bc433816bac9a052271b80ea0286014cb7291563692a8bbc28d0b0744a76000000c027c3ee0100b598ac3fd0ad80a96e020027504817a346e01bc433816bac9a00125d480ea0286014cb728442a9b9d008b701b9015020d10c82c401a041bc433804222059bcf0af705c41
private def o71q5x67 : List Note := unpackNotes 84 588 91 90 585 582 0x148052fc16725f82da0620080040022f0082402004802001000851c29200000060047343488e0dc911c2880005e000000000060000007246e7eac8dcfea80005e0000014000001800000000000c0001c8497aa11f8a1ea0fe1b83011ebe7c05e18ac274000001818ac25c000000300a257d4045b2f101538d0c052510501f3e97403788673921fe96a3ab49141489c66000000c0ea0286014cb729790d053902d80a3c013e1f7023f278407cfa5d0005253c02016b302f468dc03788673936079ca3162c84004975a000000c0ea0286014cb729791c094900e894fc013e1f700805acc07fa15b0152dc04004ea0902f468dc0378867214c13eb22ef0a34087441cd37000000603a587fa15b0d0a96e020e09046593c01206f10ce0225cb998fc1f8bdc65
private def o71q5x68 : List Note := unpackNotes 85 588 92 90 585 581 0x29e1510000014000000c0080040020048021a01003401000000c00429697e0ab897e0b880000120024000000c0000000000a000000600911c138911c28800000000000005000000300000000c000005457822373faa0fe1b83011ebe7c0031584e8000001818ac25c000000300a257d4045b2f101538d0c052510503021f94039a3510126f3143f143d41489c6e03a80a180532dca086829e800000182d80a3c013e1f7023f27840d0945101538d0c02016b302f468dc0378867062bd7043ab4914004975a0000006075014300a65b9411c094900e894fc013e1f700805acc07fa15b0152dc04004ea0902f468dc0378867095b5b143162c859048305792000000601210532dca04100b59810193c1a4c12380b9d80241fe856c054b7011a2ae0fa438bd1a3700de219c07542a15187dbb45c99
private def o71q5x69 : List Note := unpackNotes 83 588 92 89 585 582 0x11180412010024010480400dd6a744f097144f0ad00d00000005000000302b024004809001a000000c07297e0a3897e0b880005e04800900000000000a00000060728469218911c28829288285e54ed40fe50fe5e100b5983f86e0c08f5f3e00000050000003062b099031584b8000000c0512bea045b2f139603a78446e7f540805acc17a346e03788672f2d75944000000c29138dc0ea028602996e5086829c82d80a3c027c3ee08fc9e10684a289c893798a1f8a1ea009d4120bd1a3701bc4339796baca2000000600497520750143014cb72847025240744a7e013e1f70100b5981fe856cc529d6750ead2450ab83ed00000030bd1a3701bc4339396bac9a5a469684938ea028602996e50100b598032783474808b45173c289fc0ff42b62a1deec092862c58e81282064f0680834923d6e00d044a910587dbb45c99
private def o71q5x70 : List Note := unpackNotes 78 588 92 89 585 582 0x10480400db69762e2eb162e3010158c004800901200375513c20c513c2b403400000014000000d580000060090012024006801ca5f820625f82e20512bea045b2f12f1538d0c0a4a20a127d159a8024100b5983f86e0c08f5f3e0031584e8000001831584b9c9ba3eb224470a211f93c20d094512f1538d0c0402d660bd1a3701bc43382d75944000000c29138dc0ea028602996e5086829c82d80a3ce5c1eb2d11b9fd502016b303fd0ad978a96e02004ea0d00000030bd1a3701bc43382d7593400497520750143014cb72847025240744a7e72c0254c87e287a878513f81fe856cbc54b701055c1f6800000185e8d1b80de219c16bac9a08d2d0903a80a180a65b940402d6600c9e0d1d04c2e88743ab490402431fe856c0a96e0202093ca588802410de219c04225930a5008965994d1803278342422b692b19434661ccd
private def o71q5x71 : List Note := unpackNotes 70 588 92 89 582 582 0x4800db562e2d7162e30101504604800900000061200375513c0ec513c2b4034018ac274000000c18ac25cac000003091b923940121538d0c254c7c3900682016b307f0dc19c8365e0a25f82e20532dca10d053905b014797827c3ee12b02f1880242a71a180805acc17a346e037886705aeb288000001852271b9c99ea40a24470a20532dca197e69905b014797827c3ee02016b303fd0ad8152dc14000000c013a82417a346e037886705aeb2680092ea4e560cbe111b9fd502996e50100b5980327834bc808b4900000030f0a27f03fd0ad8152dc0415707d20bd1a3701bc43382d7593411a5a126adff04287e287a8b2d25cbc166534600c9e0d060109a80000019f2267a2c0ff42b6054b7011948501f44ca7f56b01bc4338896bac9a02100b5980ca7c46e9a2e18a1d01
private def o71q5x72 : List Note := unpackNotes 63 588 92 89 580 582 0x4800000600db51b32ef162e3010158c47af9f00480090000006120cb2d08037525f0be4513c2b40345aeb26829138cc000000d58ea028602996e50915c0aa401204f87dc250b7aed00682016b305e8d1b9c8b14fc225f82e216bac9a0024ba92f1d4050c0532dca1270f204802409f0fb80805acc0ff42b6054b7010027506800000185e8d1b9ca1995c224470a216bac9a08d2d092f1d4050c0532dca02016b30064f0682022d24000000c3c289fc0ff42b6054b701055c1f482f468dce59e44bd11b9fd50b5d64d0100b59978f0107a0b4972b00000030b329a30064f06830084c41133d1607fa15b02a5b80848501f414fead623348c2310fc50f50090426ea3b01d248f59800000180682064f0680e9070aa401a08a96e0203a074cf1a2e18a1d09
private def o71q5x73 : List Note := unpackNotes 54 588 92 24 582 581 0x100cb2d0006b48b58b82c5c60202a1d405080a65b9015c0aa002409f0fb085bd76006b499b846289e15a01a2d759300092eb000000183a80a1014cb72070f204004813e1f6359d088800d3c63f1c17a346c1fe83804bf05c42d75930234b4201d405080a65b9095cdc690024832f83078513f03fd0ad02a5b80055c1f600000030bd1a36197ac4024470a216bac9823d75480ea028420cbe0c16653440193c181804268000000c2267a281fe8568152dc0048501f029fd5a82652e6a046e7f5402413751d2a3c041e0206fea500000033cb329a200c9e0c34c02130040142d41c7fa15a054b700256576dab2a6991d3d
private def o71q5x74 : List Note := unpackNotes 51 588 92 26 584 582 0xdd7b29da1dc9e34940940532dc82410c82c0036d08b58b82c5c60202b181bc433016bac98241cad6680240532dc8243380840037502ffffc289e15a01a121407c04cb5b18000001ab037886602d75930480c15e200480a65b9048afc7d6006878c7e3807fa15a7231702504bf05c4121407c029fd5a9781bc433016bac98242a6e58002420cbe0c05994d100193c18060109801133d0c000000c07fa15a6a447d750488e144121407c0202ccf9c040de219938832f83004dd47403c041e001bfa94000000c0b329a2003278300c0213000050b5007fa15a1236b657046e7f5402410d0923d64000000c0341026ea3a020f0107804241b22c9004820193c1804242af638b2a6991d41
private def o71q5x75 : List Note := unpackNotes 44 588 92 26 581 582 0x1a99933adc9e349409406f10cc2410c82c0036d13490f82c5c60202a07fa15a460a96e0024046593802406f10cc24338084003750911f48289e15a01a0c0213002267a1800000180ff42b4ac152dc00483ca58800480de219848afc7d600684197c180b329a272286d0684bf05c40c0213000050b5007fa15a5e0a96e002442b62b002406f10cc0832f83004dd47403c041e001bfa94000000c0b329a2523b7a568488e1440c021300290265e28012080605a5170a59cba32088ffe804290f5f000000193131dc22009ba8e8078083c1a0f9c8201c2cca6884f4a05f56c460961d69
private def o71q5x76 : List Note := unpackNotes 39 588 92 26 581 582 0x35332675b93c6928128152dc0048248f5b006da26921f058b8c04056300c9e0c030084c048849ff30048152dc004820e154006ea31191c0513c2b403423130f80ecdfb50000003560193c1806010980907e5e8600902a5b80090d3504400d0832f83004dd474d46bb499097e0b8823130f80a76f072b00c9e0c030084c00132f1400900605a5014b39740223ffa01a0ff100af0f170000003009ba8e889239e721223851031043507802a0a407761300000030090429672e808223ffa014802bd4a0090409ba8e8085a3fa2c460961d69
private def o71q5x77 : List Note := unpackNotes 34 588 92 26 581 582 0x1a90901c5c9e34940940193c18241247ad8036d1b032342c5c60202a026ea3a460f01078243049bc80240193c18241070aa003751d0e1d4289e15a01a0d07f88057878b8000001804dd474ac1e020f0481b22c9004803278304869a82200680302d280a59cba4a2f694384bf05c468683fc4070d33cd2009ba8e8b83c041e1d05b4808009040327830080605a51703a328a32139ee804c2af8d98000001814b397446a7e370c0911c268148290534f0c01a081c6f04c460961d69
private def o71q5x78 : List Note := unpackNotes 30 588 92 26 580 581 0x1148480e2e4f1a4a04a00c9e0c01070aa0035a24aa1a858b8c0405404dd47403c041e006c8b2401200c9e0c034d4110035a168e5b0513c2b40341a0ff100699e670000003009ba8e8078083c016d20200240193c1868796470006851fcb880a59cba34818adf097e0b8821a0ff100820d79b0204dd474083c041e03a30250c8044e0746514484e7ba002042040c000000c30a59cba34be98a8d6841add9d
private def o71q5x79 : List Note := unpackNotes 27 588 92 26 580 70 0x1a8a1f135c9e34940945026ea3a12083855001b68ebc5ce162e3010151429672e918223ffa09002bd4a0091409ba8e84869a822006da1cff640513c2b4034509cf7400a042040c000000c2852ce5d230447ff41211da0a00122813751d1d0f2c8e000d00d6b46131562b622a30ef1f84bf05c409cf740241a88950048111ffd0909117ec02a01e44c02423f62100000030090657b44d6841add9d
private def o71q5x80 : List Note := unpackNotes 23 588 92 26 581 582 0x6a287c4d7278d250250223ffa09029a78600db475e2e70b1718080ac6074651404e7ba0090c69ec60090223ffa09067e61400d946af7270a27856806922eb97b80c6f6e0780000019703a328a0273dd00035112a0090223ffa110875eb000d0406b5a30587560990d1dff04825f82e205203dbb200341882db386000000604a082fc62cd6841add9d
private def o71q5x81 : List Note := unpackNotes 19 588 92 25 581 70 0x1af49186b93c6928128a0e8ca284829a78600db5836662162e301015147560992303c89802423f6230048a0e8ca284867e61400d8515478e144f0ad00d0f7195c0473b7b0000003063ab04c8381e44c01a1268550024707465142443af58006922fab40004a278fb5ce980319dd1
private def o71q5x82 : List Note := unpackNotes 18 588 92 25 580 69 0x45e9230d7278d25025283a328a1433f30a006b53a9f94162e30101528eac132140f22600a1268550024a0e8ca28510ebd6001a92f311c8513c2b40343dc65700062d48000000c1d5826401e44c00348cf800481d1945121ad77c00a878fb5ce980319dd1
private def o71q5x83 : List Note := unpackNotes 17 588 92 25 580 70 0x1af49186b93c6928128a0791300480f6ec800d953a9f94162e3010156c4924f3051ee32b82473d5490048a0791300482ee76400d25556a66144f0ad00d486e37cc000000c02424927981ee32b80c831f600901e44c001ad77c00a84cbfb6e980319dd1
private def o71q5x84 : List Note := unpackNotes 14 588 92 25 580 70 0xd6436ee5c9e3494094512493cc2407b764006d2e43c850b1718080a863f5b8a8b8468ab40a0dc6fa8024512493cc241773b20069bb48fed2144f0a90190468ab400bd1a700484924f312679732e980319de5
private def o71q5x85 : List Note := unpackNotes 11 588 92 25 580 69 0x1ac86ddcb93c6928129423455a1232597480372e43c850b1718080a8124cc70379bc10f34fa9ac012508d156848a9ed3600d2ed81ca10513c2a409521e723ee980319de9
private def o71q5x86 : List Note := unpackNotes 10 588 92 25 580 69 0x8b21b772e4f1a4a04a508d156828a9ed3600d4b7179782c5c60202a049331c0de6f040cc42e1d0049423455a01c21fa00352e1ede4fdcf3c1e0d
private def o71q5x87 : List Note := unpackNotes 9 588 92 25 580 69 0x8b21b772e4f1a4a04a508d1568287087e800d2a5704582c5c60202a049331c0de6f04036f38d004823455a128cf748fdcf3c1e19
private def o71q5x88 : List Note := unpackNotes 9 588 92 25 579 68 0x1aada4cbb93c692812a824998e487087e800d96e48ea858b8c04054352e1180e69580002c2d6009024998e08cf748fdcf3c1e19
private def o71q5x89 : List Note := unpackNotes 8 588 92 25 580 68 0x6ab6932ee4f1a4a04aa1cd2b01209d71980355b923aa162e30101503cd3f624275c6600d0734ac00410520fdcf3c1e19
private def o71q5x90 : List Note := unpackNotes 7 588 92 25 580 68 0x35033a3b7278d250255079a7ec504eb8cc01b33f2c90a162e3010190275c6600d03cd3f60410520fdcf3c1e19
private def o71q5x91 : List Note := unpackNotes 5 64 92 25 580 68 0x12819d1db93c69289283cd3f602517a35880c60235d058b8c0431a0eecf0fdcf3c10e94
private def o71q5x92 : List Note := unpackNotes 4 588 93 25 580 68 0x25033a3b393c692812aa8c571c1060827006a71ef4c913fd6c1e41
private def o71q5x93 : List Note := unpackNotes 4 588 93 25 579 68 0xd2dfd61ce4f1a4a04a3eb9b6820c104e00d31ef4c913fd6c1e41
private def o71q5x94 : List Note := unpackNotes 4 588 93 25 579 67 0x52dfd61ce4f1a4a04a3eb9b68121aa8a00d2348f0513fd6c1e41
private def o71q5x95 : List Note := unpackNotes 4 588 93 25 579 68 0xd066dcb0e4f1a4a04a0a4e898121aa8a00d2348f0513fd6c1e41
private def o71q5x96 : List Note := unpackNotes 4 588 93 24 579 67 0x50cdb961c9e3494094293a2606b0a250069e8f8c513fd6c1e41
private def o71q5x97 : List Note := unpackNotes 4 588 93 23 579 67 0x519b72c393c6928128a4e8981c876b0034a0c6cd13fd6c1e41
private def o71q5x98 : List Note := unpackNotes 4 588 93 23 579 68 0xd6d825a393c6928128aa441c1c876b0034a0c6cd13fd6c1e41
private def o71q5x99 : List Note := unpackNotes 3 64 93 23 580 68 0x96d825a393c692892473ee7020a0c6cd13fd6c10ea0
private def o71q5x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b0720
private def o71q5x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b0720
private def o71q5x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f973a
private def o71q5x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
private def o71q5x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973a
def plan71q5 : List Round := [(10,o71q5x0),(61,o71q5x1),(119,o71q5x2),(348,o71q5x3),(543,o71q5x4),(1166,o71q5x5),(2947,o71q5x6),(3848,o71q5x7),(7809,o71q5x8),(11774,o71q5x9),(14245,o71q5x10),(20332,o71q5x11),(32877,o71q5x12),(50489,o71q5x13),(57691,o71q5x14),(83963,o71q5x15),(105882,o71q5x16),(118326,o71q5x17),(162292,o71q5x18),(197743,o71q5x19),(261426,o71q5x20),(368872,o71q5x21),(433585,o71q5x22),(468962,o71q5x23),(546165,o71q5x24),(588159,o71q5x25),(679364,o71q5x26),(1083936,o71q5x27),(1227083,o71q5x28),(1467814,o71q5x29),(1555421,o71q5x30),(2053685,o71q5x31),(2166190,o71q5x32),(2531555,o71q5x33),(2941299,o71q5x34),(3240818,o71q5x35),(3732271,o71q5x36),(4277607,o71q5x37),(4472013,o71q5x38),(5545264,o71q5x39),(5781200,o71q5x40),(6275577,o71q5x41),(6534330,o71q5x42),(8258831,o71q5x43),(10304056,o71q5x44),(11063491,o71q5x45),(11458577,o71q5x46),(12280398,o71q5x47),(13595036,o71q5x48),(14055844,o71q5x49),(16538025,o71q5x50),(18176960,o71q5x51),(19934794,o71q5x52),(21817143,o71q5x53),(22473252,o71q5x54),(24530581,o71q5x55),(25978498,o71q5x56),(26726033,o71q5x57),(30708545,o71q5x58),(37011975,o71q5x59),(38978966,o71q5x60),(39991354,o71q5x61),(42075163,o71q5x62),(50015053,o71q5x63),(53741324,o71q5x64),(60409697,o71q5x65),(61814515,o71q5x66),(64697512,o71q5x67),(69209634,o71q5x68),(75588028,o71q5x69),(80653661,o71q5x70),(85969737,o71q5x71),(89656928,o71q5x72),(95408521,o71q5x73),(103502487,o71q5x74),(107737340,o71q5x75),(116595554,o71q5x76),(128423603,o71q5x77),(130893217,o71q5x78),(143779788,o71q5x79),(146467188,o71q5x80),(154755766,o71q5x81),(160473625,o71q5x82),(169345680,o71q5x83),(181741270,o71q5x84),(188188231,o71q5x85),(191475284,o71q5x86),(198178383,o71q5x87),(219346552,o71q5x88),(234371394,o71q5x89),(242166869,o71q5x90),(258339575,o71q5x91),(266723142,o71q5x92),(279679019,o71q5x93),(307000902,o71q5x94),(311742141,o71q5x95),(356925699,o71q5x96),(373025107,o71q5x97),(401060175,o71q5x98),(418622279,o71q5x99),(436754938,o71q5x100),(442928057,o71q5x101),(461840496,o71q5x102),(494699149,o71q5x103),(515237580,o71q5x104),(536408990,o71q5x105),(543609010,o71q5x106),(565644440,o71q5x107),(588343089,o71q5x108),(603850478,o71q5x109),(611718133,o71q5x110),(660550758,o71q5x111),(703429984,o71q5x112),(712250315,o71q5x113),(730139562,o71q5x114),(757602647,o71q5x115),(785833279,o71q5x116),(795416501,o71q5x117),(854769496,o71q5x118),(875272801,o71q5x119),(906716613,o71q5x120),(949950439,o71q5x121),(1006145595,o71q5x122),(1052867449,o71q5x123),(1113536148,o71q5x124),(1163928766,o71q5x125),(1202831123,o71q5x126),(1242700611,o71q5x127),(1269825410,o71q5x128),(1325404700,o71q5x129),(1368271485,o71q5x130),(1397421386,o71q5x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q5 : Segment.Describes 6 13 1330644130 1417710524 2 (result 6 13 plan6q5).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q5 : Segment.Describes 71 13 1330644130 1417710524 2 (result 71 13 plan71q5).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value5 : ones 6697415 (unionWord (result 6 13 plan6q5).2 (result 71 13 plan71q5).2)=6646449 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual5 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+5))+87))).card=6646449 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=5) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q5 good71q5 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value5
end PrimeFourthUniversal.Cross.Split87
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H2 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.main PrimeFourthUniversal.Cross.Split87.actual3 PrimeFourthUniversal.Cross.Split87.actual4 PrimeFourthUniversal.Cross.Split87.actual5
