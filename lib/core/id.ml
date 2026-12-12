type t = int

let counter =
  let id = ref 0 in
  fun () -> let i = !id in incr id; i

let modul() = counter()
let typ  () = counter()
let var  () = counter()


let none = -1
