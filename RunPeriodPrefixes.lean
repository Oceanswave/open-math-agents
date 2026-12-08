import PeriodicContinuantExample
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh

def heightAt (n i:ℕ):ℕ:=max (mesh n i).b (mesh n i).d

theorem parent_height (n j:ℕ):heightAt n (j/2)≤heightAt (n+1) j:=by
  let q:=j/2
  rcases Nat.mod_two_eq_zero_or_one j with even|odd
  · have eq:j=2*q:=by dsimp [q];omega
    change heightAt n q≤heightAt (n+1) j
    rw [eq,heightAt,heightAt,mesh_left]
    simp only [Box.left];omega
  · have eq:j=2*q+1:=by dsimp [q];omega
    change heightAt n q≤heightAt (n+1) j
    rw [eq,heightAt,heightAt,mesh_right]
    simp only [Box.right];omega

theorem ancestor_height (n d j:ℕ):heightAt n (j/2^d)≤heightAt (n+d) j:=by
  induction d generalizing j with
  | zero=>simp
  | succ d ih=>
    have h:=(ih (j/2)).trans (parent_height (n+d) j)
    simpa only [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2 (2^d),Nat.add_assoc] using h

theorem example_all_prefixes {h n d:ℕ} (drop:d≤3800042) (len:n+d=3800042*h) (bit:Bool):
    let w:=copies (lateBlock 100000 42) h
    heightAt n (index bit w/2^d)^2≤2^3800042*2^n:=by
  let B:=lateBlock 100000 42
  let w:=copies B h
  have bp:∀r∈B,0<r:=by
    intro r hr
    change r∈(8*100000+42)::extremalRuns (10*100000) at hr
    rcases List.mem_cons.mp hr with eq|eq
    · omega
    · exact extremal_positive _ _ eq
  have rp:∀r∈w,0<r:=(periodic_bound bp (block_denom (by decide) (by decide)) h).2
  obtain ⟨cap,ws,_⟩:=near_example h
  change (den w).1^2≤2^w.sum at cap
  change w.sum=3800042*h at ws
  have lev:n+d=w.sum:=len.trans ws.symm
  have top:heightAt w.sum (index bit w)=(den w).1:=maximum w bit rp
  have a:=ancestor_height n d (index bit w)
  rw [lev,top] at a
  have lo:=(Nat.pow_le_pow_left a 2).trans cap
  rw [←lev,pow_add] at lo
  exact lo.trans (by rw [Nat.mul_comm (2^3800042)];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) drop))

#print axioms ancestor_height
#print axioms example_all_prefixes
end MinkowskiSeparation.RunGrowth.Continuant

