/- Integer lower bounds for the endpoint checks. -/
namespace S11.Trial
def width (n i j : Nat) : Nat :=
  let x := n*n-i*i
  let y := 2*n*i
  let m := n*n-j*j
  let z := 2*n*j
  1000000 * (x*m + y*z + (x*z-y*m) + (y*m-x*z)) / (n*n+j*j)
def height (n i c d gap : Nat) (overlap : Bool) : Nat :=
  let q := 1000000 * (n*n+i*i)
  let m := if overlap then q else
    (q + min (width n i c) (width n i d))/2
  m - ((q*gap*gap + 2*n*n - 1)/(2*n*n))
end S11.Trial
