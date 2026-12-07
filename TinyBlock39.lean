import TinyCore
import CertifiedRoots
namespace PowerfulEuclid.Three
def t39c0 : List Tiny := [⟨u281,u353,u521,[]⟩,
⟨u281,u401,u409,[]⟩,
⟨u281,u401,u433,[]⟩,
⟨u281,u401,u449,[]⟩,
⟨u281,u401,u457,[]⟩,
⟨u281,u409,u433,[]⟩,
⟨u281,u409,u449,[]⟩,
⟨u281,u409,u457,[]⟩,
⟨u281,u433,u449,[]⟩,
⟨u281,u433,u457,[]⟩,
⟨u281,u449,u457,[]⟩,
⟨u313,u337,u353,[]⟩,
⟨u313,u337,u401,[]⟩,
⟨u313,u337,u409,[]⟩,
⟨u313,u337,u433,[]⟩,
⟨u313,u337,u449,[]⟩,
⟨u313,u337,u457,[]⟩,
⟨u313,u337,u521,[]⟩,
⟨u313,u353,u401,[]⟩,
⟨u313,u353,u409,[]⟩,
⟨u313,u353,u433,[]⟩,
⟨u313,u353,u449,[]⟩,
⟨u313,u353,u457,[]⟩,
⟨u313,u353,u521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c0 : t39c0.all Tiny.test=true := by decide +kernel
def t39c1 : List Tiny := [⟨u313,u401,u409,[]⟩,
⟨u313,u401,u433,[]⟩,
⟨u313,u401,u449,[]⟩,
⟨u313,u401,u457,[]⟩,
⟨u313,u409,u433,[]⟩,
⟨u313,u409,u449,[]⟩,
⟨u313,u409,u457,[]⟩,
⟨u313,u433,u449,[]⟩,
⟨u313,u433,u457,[]⟩,
⟨u313,u449,u457,[]⟩,
⟨u337,u353,u401,[]⟩,
⟨u337,u353,u409,[]⟩,
⟨u337,u353,u433,[]⟩,
⟨u337,u353,u449,[]⟩,
⟨u337,u353,u457,[]⟩,
⟨u337,u401,u409,[]⟩,
⟨u337,u401,u433,[]⟩,
⟨u337,u401,u449,[]⟩,
⟨u337,u401,u457,[]⟩,
⟨u337,u409,u433,[]⟩,
⟨u337,u409,u449,[]⟩,
⟨u337,u409,u457,[]⟩,
⟨u337,u433,u449,[]⟩,
⟨u353,u401,u409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c1 : t39c1.all Tiny.test=true := by decide +kernel
def t39c2 : List Tiny := [⟨u353,u401,u433,[]⟩,
⟨u353,u401,u449,[]⟩,
⟨u353,u401,u457,[]⟩,
⟨u353,u409,u433,[]⟩,
⟨u353,u409,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c2 : t39c2.all Tiny.test=true := by decide +kernel
def vals39 := (t39c0.map Tiny.value++(t39c1.map Tiny.value++t39c2.map Tiny.value))
theorem all39 : ∀ d∈vals39,ExcludesDivisor d := (append_table (tabulated ok_t39c0) (append_table (tabulated ok_t39c1) (tabulated ok_t39c2)))
end PowerfulEuclid.Three
