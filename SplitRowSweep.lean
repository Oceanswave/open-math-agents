import RationalRowSweep
import FiveByOrbitChains
open private MinkowskiSeparation.LevelTest.unit_bounds MinkowskiSeparation.LevelTest.code_value from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem row_cover_persists (up:Bool) (h d:ℕ) (x y:ℝ):rowCover up h x y → rowCover up (h+d) x y:=by
  intro hit t ht
  obtain ⟨j,fit,low,hi⟩:=hit t ht
  have fit':2^d*j≤2^(h+d):=by rw [pow_add,mul_comm (2^h)];exact Nat.mul_le_mul_left _ fit
  have dy:vout up (h+d) (2^d*j)=vout up h j:=by unfold vout;rw [ordinate_lift]
  have fr:vin up (h+d) (2^d*j)=vin up h j:=by unfold vin point;rw [vertex_lift]
  exact ⟨2^d*j,fit',dy ▸ low,fr ▸ hi⟩

theorem sweep_persists (up:Bool) (h d:ℕ) (x y:ℚ):sweep up h x y=true → sweep up (h+d) x y=true:=by
  simp only [sweep_correct,←events_local,←row_cover_events]
  exact row_cover_persists up h d x y

def sweepCode (up:Bool) (h p q a b:ℕ):Bool:=sweep up h ((p:ℚ)/q) ((a:ℚ)/b)

theorem chain_sweep {p q a b:ℕ} (Q:0<q) (B:0<b) (F:p≤q) (G:a≤b) (up:Bool):
    (∃cs:List (ℕ×ℕ),checkChain up a b cs p q=true) ↔ ∃h:ℕ,sweepCode up h p q a b=true:=by
  let hf:=MinkowskiConstruction.exists_question
  have unit (u v:ℕ) (vpos:0<v) (fits:u≤v):(((u:ℚ)/v:ℚ):ℝ)∈Icc (0:ℝ) 1:=by
    push_cast;exact ⟨by positivity,(div_le_one (by exact_mod_cast vpos)).mpr (by exact_mod_cast fits)⟩
  have e:=orbit_ever_rational hf (unit p q Q F) (unit a b B G) up
  push_cast at e
  change _ ↔ ∃h:ℕ,sweep up h ((p:ℚ)/q) ((a:ℚ)/b)=true
  rw [←e]
  constructor
  · rintro ⟨cs,valid⟩
    exact ⟨cs.length,(integer_orbit_comparison Q B F G hf up cs.length).mpr ⟨cs,rfl,valid⟩⟩
  · rintro ⟨k,lt⟩
    obtain ⟨cs,_,valid⟩:=(integer_orbit_comparison Q B F G hf up k).mp lt
    exact ⟨cs,valid⟩

def splitSweep (s:Box) (h:ℕ):Bool:=
  let l:=codeQ (lowerQ s);let r:=codeQ (upperQ s);let p:=2*s.j+1;let q:=2*s.m
  sweepCode true h p q l.1 l.2 || sweepCode false h p q r.1 r.2 ||
    sweepCode false h l.1 l.2 p q || sweepCode true h r.1 r.2 p q

theorem five_iff_sweeps:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n i:ℕ,splitCandidate n i → ∃h:ℕ,splitSweep (mesh n i) h=true:=by
  rw [five_iff_certificates]
  unfold everySplitEscapes
  apply forall_congr';intro n;apply forall_congr';intro i;apply forall_congr';intro cand
  let s:=mesh n i
  have M:2*s.j+1≤2*s.m:=by change 2*i+1≤2*2^n;have e:=cand.1;omega
  have P:0<2*s.m:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  obtain ⟨L,R⟩:=MinkowskiSeparation.LevelTest.unit_bounds cand.1 MinkowskiConstruction.exists_question
  obtain ⟨lp,lf,_⟩:=MinkowskiSeparation.LevelTest.code_value (lowerQ s) L
  obtain ⟨rp,rf,_⟩:=MinkowskiSeparation.LevelTest.code_value (upperQ s) R
  change (∃cs,failedChain s cs=true) ↔ ∃h,splitSweep s h=true
  simp only [failedChain,splitSweep,Bool.or_eq_true,exists_or]
  rw [chain_sweep P lp M lf,chain_sweep P rp M rf,chain_sweep lp P lf M,chain_sweep rp P rf M]
#print axioms sweep_persists
#print axioms chain_sweep
#print axioms five_iff_sweeps
end MinkowskiSeparation.LevelTest
