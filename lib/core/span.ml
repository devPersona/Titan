type t = { s: Pos.t; e: Pos.t }

let make start stop = { s = start; e = stop }
let of_pos pos  = make pos pos
let touch s1 s2 = s1.e = s2.s
let start s     = of_pos s.s
let stop  s     = of_pos s.e
let join  s1 s2 = { s = s1.s; e = s2.e }