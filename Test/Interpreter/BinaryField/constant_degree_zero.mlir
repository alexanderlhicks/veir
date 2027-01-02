// RUN: not veir-interpret %s 2>&1 | filecheck %s

// The verifier rejects the program before it runs: the ring of degree 0 has one element.
// CHECK: Error verifying input program: binary_field.constant: Expected result to have BinaryFieldType of positive degree, but found !binary_field.elem<0, 0x0> instead
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !binary_field.elem<0, 0x0>}> ({
    %a = "binary_field.constant"() <{ "value" = 0 : i0 }> : () -> !binary_field.elem<0, 0x0>
    "func.return"(%a) : (!binary_field.elem<0, 0x0>) -> ()
  }) : () -> ()
}) : () -> ()
