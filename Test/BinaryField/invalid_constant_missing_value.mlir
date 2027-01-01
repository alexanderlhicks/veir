// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: binary_field.constant: missing 'value' property
"builtin.module"() ({
  %0 = "binary_field.constant"() : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
