// Small WebGL2 layer and matrix helpers. No external library is loaded.
export function program(gl, vertex, fragment, name = 'shader') {
  const p = gl.createProgram();
  for (const [type, src] of [
    [gl.VERTEX_SHADER, vertex],
    [gl.FRAGMENT_SHADER, fragment],
  ]) {
    const s = gl.createShader(type);
    gl.shaderSource(s, '#version 300 es\nprecision highp float;\nprecision highp int;\nprecision highp sampler2D;\nprecision highp sampler3D;\n' + src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost())
      throw Error(name + ': ' + gl.getShaderInfoLog(s));
    gl.attachShader(p, s);
  }
  gl.linkProgram(p);
  if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost())
    throw Error(name + ': ' + gl.getProgramInfoLog(p));
  const at = {};
  const n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS) || 0;
  for (let i = 0; i < n; i++) {
    const u = gl.getActiveUniform(p, i),
      key = u.name.replace(/\[0\]$/, '');
    at[key] = { loc: gl.getUniformLocation(p, u.name), type: u.type, size: u.size };
  }
  // Set uniforms by plain name. Unused names are ignored on purpose.
  const set = (values) => {
    let unit = 0;
    for (const [k, v] of Object.entries(values)) {
      const u = at[k];
      if (v && v.texture) {
        gl.activeTexture(gl.TEXTURE0 + unit);
        gl.bindTexture(v.target, v.texture);
        if (u) gl.uniform1i(u.loc, unit);
        unit++;
        continue;
      }
      if (!u) continue;
      if (u.type === gl.FLOAT) u.size > 1 ? gl.uniform1fv(u.loc, v) : gl.uniform1f(u.loc, v);
      else if (u.type === gl.FLOAT_VEC2) gl.uniform2fv(u.loc, v);
      else if (u.type === gl.FLOAT_VEC3) gl.uniform3fv(u.loc, v);
      else if (u.type === gl.FLOAT_VEC4) gl.uniform4fv(u.loc, v);
      else if (u.type === gl.FLOAT_MAT4) gl.uniformMatrix4fv(u.loc, false, v);
      else if (u.type === gl.FLOAT_MAT3) gl.uniformMatrix3fv(u.loc, false, v);
      else if (u.type === gl.INT_VEC2) gl.uniform2iv(u.loc, v);
      else gl.uniform1i(u.loc, v);
    }
  };
  return { use: (values = {}) => (gl.useProgram(p), set(values)), id: p };
}

export function texture(gl, { size, format = 'rgba8', data = null, linear = false, repeat = false }) {
  const volume = size.length === 3;
  const target = volume ? gl.TEXTURE_3D : gl.TEXTURE_2D;
  const [internal, layout, type] = {
    rgba8: [gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE],
    rgba16f: [gl.RGBA16F, gl.RGBA, gl.FLOAT],
    r8: [gl.R8, gl.RED, gl.UNSIGNED_BYTE],
    rgb8s: [gl.RGB8_SNORM, gl.RGB, gl.BYTE],
    rg8: [gl.RG8, gl.RG, gl.UNSIGNED_BYTE],
    r32f: [gl.R32F, gl.RED, gl.FLOAT],
    rg16f: [gl.RG16F, gl.RG, gl.FLOAT],
    rg32f: [gl.RG32F, gl.RG, gl.FLOAT],
    rgba32f: [gl.RGBA32F, gl.RGBA, gl.FLOAT],
    depth: [gl.DEPTH_COMPONENT24, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT],
  }[format];
  const t = { texture: gl.createTexture(), target, size };
  gl.bindTexture(target, t.texture);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
  const filter = linear ? gl.LINEAR : gl.NEAREST,
    wrap = repeat ? gl.REPEAT : gl.CLAMP_TO_EDGE;
  gl.texParameteri(target, gl.TEXTURE_MIN_FILTER, filter);
  gl.texParameteri(target, gl.TEXTURE_MAG_FILTER, filter);
  gl.texParameteri(target, gl.TEXTURE_WRAP_S, wrap);
  gl.texParameteri(target, gl.TEXTURE_WRAP_T, wrap);
  if (volume) {
    gl.texParameteri(target, gl.TEXTURE_WRAP_R, wrap);
    gl.texImage3D(target, 0, internal, ...size, 0, layout, type, data);
  } else gl.texImage2D(target, 0, internal, ...size, 0, layout, type, data);
  t.write = (values, box = null) => {
    gl.bindTexture(target, t.texture);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
    if (volume) gl.texSubImage3D(target, 0, 0, 0, 0, ...size, layout, type, values);
    else if (box) gl.texSubImage2D(target, 0, ...box, layout, type, values);
    else gl.texSubImage2D(target, 0, 0, 0, ...size, layout, type, values);
  };
  t.free = () => gl.deleteTexture(t.texture);
  return t;
}

export function mesh(gl, attributes, index = null) {
  const vao = gl.createVertexArray(),
    buffers = [];
  gl.bindVertexArray(vao);
  let count = 0;
  attributes.forEach(([data, size], i) => {
    const b = gl.createBuffer();
    buffers.push(b);
    gl.bindBuffer(gl.ARRAY_BUFFER, b);
    gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
    gl.enableVertexAttribArray(i);
    gl.vertexAttribPointer(i, size, gl.FLOAT, false, 0, 0);
    count = data.length / size;
  });
  if (index) {
    const b = gl.createBuffer();
    buffers.push(b);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b);
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, index, gl.STATIC_DRAW);
    count = index.length;
  }
  gl.bindVertexArray(null);
  return {
    draw(mode = gl.TRIANGLES) {
      if (!count) return;
      gl.bindVertexArray(vao);
      if (index) gl.drawElements(mode, count, gl.UNSIGNED_INT, 0);
      else gl.drawArrays(mode, 0, count);
      gl.bindVertexArray(null);
    },
    free() {
      buffers.forEach((b) => gl.deleteBuffer(b));
      gl.deleteVertexArray(vao);
    },
  };
}

// Column-major 4×4 matrices.
export const mat = {
  mul(a, b) {
    const o = new Float32Array(16);
    for (let c = 0; c < 4; c++)
      for (let r = 0; r < 4; r++)
        for (let k = 0; k < 4; k++) o[4 * c + r] += a[4 * k + r] * b[4 * c + k];
    return o;
  },
  perspective(fov, aspect, near, far) {
    const f = 1 / Math.tan(fov / 2),
      o = new Float32Array(16);
    o[0] = f / aspect;
    o[5] = f;
    o[10] = (far + near) / (near - far);
    o[11] = -1;
    o[14] = (2 * far * near) / (near - far);
    return o;
  },
  look(eye, target, up) {
    const z = norm(sub(eye, target)),
      x = norm(cross(up, z)),
      y = cross(z, x);
    return new Float32Array([
      x[0], y[0], z[0], 0,
      x[1], y[1], z[1], 0,
      x[2], y[2], z[2], 0,
      -dot(x, eye), -dot(y, eye), -dot(z, eye), 1,
    ]);
  },
  invert(m) {
    const a = Array.from(m),
      o = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
    for (let i = 0; i < 4; i++) {
      let p = i;
      for (let r = i + 1; r < 4; r++) if (Math.abs(a[4 * i + r]) > Math.abs(a[4 * i + p])) p = r;
      for (let c = 0; c < 4; c++) {
        [a[4 * c + i], a[4 * c + p]] = [a[4 * c + p], a[4 * c + i]];
        [o[4 * c + i], o[4 * c + p]] = [o[4 * c + p], o[4 * c + i]];
      }
      const d = a[4 * i + i];
      for (let c = 0; c < 4; c++) {
        a[4 * c + i] /= d;
        o[4 * c + i] /= d;
      }
      for (let r = 0; r < 4; r++) {
        if (r === i) continue;
        const f = a[4 * i + r];
        for (let c = 0; c < 4; c++) {
          a[4 * c + r] -= f * a[4 * c + i];
          o[4 * c + r] -= f * o[4 * c + i];
        }
      }
    }
    return new Float32Array(o);
  },
  apply(m, [x, y, z]) {
    const w = m[3] * x + m[7] * y + m[11] * z + m[15];
    return [0, 1, 2].map((r) => (m[r] * x + m[4 + r] * y + m[8 + r] * z + m[12 + r]) / w).concat(w);
  },
};
export const sub = (a, b) => a.map((v, i) => v - b[i]);
export const add = (a, b, s = 1) => a.map((v, i) => v + s * b[i]);
export const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a, b) => [
  a[1] * b[2] - a[2] * b[1],
  a[2] * b[0] - a[0] * b[2],
  a[0] * b[1] - a[1] * b[0],
];
export const norm = (a) => {
  const l = Math.hypot(...a) || 1;
  return a.map((v) => v / l);
};
