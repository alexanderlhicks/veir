// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier. The second run renames add to mul.
// CHECK: Error verifying input program: binary_field.add: Expected 0 successor(s)
// MUL: Error verifying input program: binary_field.mul: Expected 0 successor(s)
"builtin.module"() ({
  "func.func"() <{sym_name = "test", function_type = (!binary_field.elem<8, 0x1b>) -> ()}> ({
  ^entry(%a : !binary_field.elem<8, 0x1b>):
    %0 = "binary_field.add"(%a, %a) [^exit] : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
  ^exit():
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
